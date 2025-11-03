#include <Arduino.h>
#include "esp_wifi.h"
#include "nvs_flash.h"
#include "esp_event.h"

#define CHANNEL 1
#define SSID_COUNT 100
#define LOG_BAUD 115200
#define BEACON_PERIOD_MS 500
#define BURST_COUNT 2
#define BURST_INTERVAL_MS 15
#define PROBE_QUEUE_SIZE 48
#define PROBE_RESPONSE_DELAY_MS 2
#define SSIDS_PER_CYCLE 5
#define RECENT_PROBE_CACHE 16

static uint8_t recent_probes[RECENT_PROBE_CACHE][6];
static int recent_probe_idx = 0;
static uint32_t last_probe_time[RECENT_PROBE_CACHE];


const char *ssids[SSID_COUNT] = {
  "AGGG1","AGGG2","AGGG3","AGGG4","AGGG5",
  "AGGG6","AGGG7","AGGG8","AGGG9","AGGG10",
  "AGGG11","AGGG12","AGGG13","AGGG14","AGGG15",
  "AGGG16","AGGG17","AGGG18","AGGG19","AGGG20",
  "AGGG21","AGGG22","AGGG23","AGGG24","AGGG25",
  "AGGG26","AGGG27","AGGG28","AGGG29","AGGG30",
  "AGGG31","AGGG32","AGGG33","AGGG34","AGGG35",
  "AGGG36","AGGG37","AGGG38","AGGG39","AGGG40",
  "AGGG41","AGGG42","AGGG43","AGGG44","AGGG45",
  "AGGG46","AGGG47","AGGG48","AGGG49","AGGG50",
  "AGGG51","AGGG52","AGGG53","AGGG54","AGGG55",
  "AGGG56","AGGG57","AGGG58","AGGG59","AGGG60",
  "AGGG61","AGGG62","AGGG63","AGGG64","AGGG65",
  "AGGG66","AGGG67","AGGG68","AGGG69","AGGG70",
  "AGGG71","AGGG72","AGGG73","AGGG74","AGGG75",
  "AGGG76","AGGG77","AGGG78","AGGG79","AGGG80",
  "AGGG81","AGGG82","AGGG83","AGGG84","AGGG85",
  "AGGG86","AGGG87","AGGG88","AGGG89","AGGG90",
  "AGGG91","AGGG92","AGGG93","AGGG94","AGGG95",
  "AGGG96","AGGG97","AGGG98","AGGG99","AGGG100"
};

static uint8_t macs[SSID_COUNT][6];
static uint32_t last_tx[SSID_COUNT];
static int beacon_rotation_idx = 0;

struct probe_event { uint8_t addr[6]; uint32_t stamp; };
static probe_event probe_q[PROBE_QUEUE_SIZE];
static volatile int probe_q_head = 0;
static volatile int probe_q_tail = 0;

static uint32_t total_beacons_sent = 0;
static uint32_t total_probes_sent = 0;
static uint32_t duplicate_probes_blocked = 0;
static uint32_t last_stats_print = 0;

static void gen_fixed_macs() {
  uint8_t base[6] = {0x02, 0x00, 0xCA, 0xDE, 0x00, 0x00};
  for (int i = 0; i < SSID_COUNT; ++i) {
    memcpy(macs[i], base, 6);
    macs[i][4] = (i >> 8) & 0xFF;
    macs[i][5] = i & 0xFF;
  }
}

static bool is_recent_probe(uint8_t addr[6]) {
  uint32_t now = millis();
  for (int i = 0; i < RECENT_PROBE_CACHE; i++) {
    if (memcmp(recent_probes[i], addr, 6) == 0) {
      if (now - last_probe_time[i] < 2000) return true;
    }
  }
  return false;
}

static void add_to_recent_probes(uint8_t addr[6]) {
  memcpy(recent_probes[recent_probe_idx], addr, 6);
  last_probe_time[recent_probe_idx] = millis();
  recent_probe_idx = (recent_probe_idx + 1) % RECENT_PROBE_CACHE;
}

static int build_beacon(uint8_t *buf, size_t buf_len, const char *ssid, uint8_t src_mac[6], uint8_t channel) {
  if (!buf || !ssid) return 0;
  size_t pos = 0;
  uint8_t dst[6] = {0xff,0xff,0xff,0xff,0xff,0xff};
  buf[pos++]=0x80; buf[pos++]=0x00;
  buf[pos++]=0x00; buf[pos++]=0x00;
  memcpy(&buf[pos], dst, 6); pos+=6;
  memcpy(&buf[pos], src_mac, 6); pos+=6;
  memcpy(&buf[pos], src_mac, 6); pos+=6;
  buf[pos++]=0x00; buf[pos++]=0x00;
  memset(&buf[pos],0,8); pos+=8;
  buf[pos++]=0x64; buf[pos++]=0x00;
  uint16_t cap = 0x0001;
  buf[pos++]=cap & 0xff; buf[pos++]=(cap>>8)&0xff;
  size_t sl = strlen(ssid);
  buf[pos++]=0x00; buf[pos++]=(uint8_t)sl;
  memcpy(&buf[pos], ssid, sl); pos+=sl;
  uint8_t rates[] = {0x82,0x84,0x8b,0x96};
  buf[pos++]=0x01; buf[pos++]=sizeof(rates);
  memcpy(&buf[pos], rates, sizeof(rates)); pos+=sizeof(rates);
  uint8_t exrates[] = {0x0c,0x12,0x18,0x24,0x30,0x48,0x60,0x6c};
  buf[pos++]=0x32; buf[pos++]=sizeof(exrates);
  memcpy(&buf[pos], exrates, sizeof(exrates)); pos+=sizeof(exrates);
  buf[pos++]=0x03; buf[pos++]=0x01; buf[pos++]=channel;
  buf[pos++]=0x05; buf[pos++]=0x04;
  buf[pos++]=0x00; buf[pos++]=0x01; buf[pos++]=0x00; buf[pos++]=0x00;
  if (pos > buf_len) return 0;
  return (int)pos;
}

static int build_probe_response(uint8_t *buf, size_t buf_len, const char *ssid, uint8_t src_mac[6], uint8_t dst_mac[6], uint8_t channel) {
  if (!buf || !ssid || !src_mac || !dst_mac) return 0;
  size_t pos = 0;
  buf[pos++]=0x50; buf[pos++]=0x00;
  buf[pos++]=0x00; buf[pos++]=0x00;
  memcpy(&buf[pos], dst_mac, 6); pos+=6;
  memcpy(&buf[pos], src_mac, 6); pos+=6;
  memcpy(&buf[pos], src_mac, 6); pos+=6;
  buf[pos++]=0x00; buf[pos++]=0x00;
  memset(&buf[pos],0,8); pos+=8;
  buf[pos++]=0x64; buf[pos++]=0x00;
  uint16_t cap = 0x0001;
  buf[pos++]=cap & 0xff; buf[pos++]=(cap>>8)&0xff;
  size_t sl = strlen(ssid);
  buf[pos++]=0x00; buf[pos++]=(uint8_t)sl;
  memcpy(&buf[pos], ssid, sl); pos+=sl;
  uint8_t rates[] = {0x82,0x84,0x8b,0x96};
  buf[pos++]=0x01; buf[pos++]=sizeof(rates);
  memcpy(&buf[pos], rates, sizeof(rates)); pos+=sizeof(rates);
  uint8_t exrates[] = {0x0c,0x12,0x18,0x24,0x30,0x48,0x60,0x6c};
  buf[pos++]=0x32; buf[pos++]=sizeof(exrates);
  memcpy(&buf[pos], exrates, sizeof(exrates)); pos+=sizeof(exrates);
  buf[pos++]=0x03; buf[pos++]=0x01; buf[pos++]=channel;
  buf[pos++]=0x05; buf[pos++]=0x04;
  buf[pos++]=0x00; buf[pos++]=0x01; buf[pos++]=0x00; buf[pos++]=0x00;
  if (pos > buf_len) return 0;
  return (int)pos;
}

void wifi_promiscuous_cb(void* buf, wifi_promiscuous_pkt_type_t type) {
  if (!buf) return;
  uint8_t *payload = ((wifi_promiscuous_pkt_t*)buf)->payload;
  if (payload[0] != 0x40) return;
  uint8_t *src = payload + 10;
  int next = (probe_q_tail + 1) % PROBE_QUEUE_SIZE;
  if (next == probe_q_head) return;
  memcpy(probe_q[probe_q_tail].addr, src, 6);
  probe_q[probe_q_tail].stamp = (uint32_t)millis();
  probe_q_tail = next;
}

static void log_err(const char *tag, esp_err_t e) {
  if (e == ESP_OK) Serial.printf("%s OK\n", tag);
  else Serial.printf("%s ERR %d (%s)\n", tag, e, esp_err_to_name(e));
}

void setup_wifi_raw() {
  esp_err_t r;
  r = nvs_flash_init();
  if (r == ESP_ERR_NVS_NO_FREE_PAGES || r == ESP_ERR_NVS_NEW_VERSION_FOUND) {
    nvs_flash_erase();
    r = nvs_flash_init();
  }
  log_err("nvs_flash_init", r);
  log_err("esp_netif_init", esp_netif_init());
  log_err("esp_event_loop_create_default", esp_event_loop_create_default());
  wifi_init_config_t cfg = WIFI_INIT_CONFIG_DEFAULT();
  log_err("esp_wifi_init", esp_wifi_init(&cfg));
  log_err("esp_wifi_set_storage", esp_wifi_set_storage(WIFI_STORAGE_RAM));
  log_err("esp_wifi_set_mode(AP)", esp_wifi_set_mode(WIFI_MODE_AP));
  log_err("esp_wifi_start", esp_wifi_start());
  log_err("esp_wifi_set_channel", esp_wifi_set_channel(CHANNEL, WIFI_SECOND_CHAN_NONE));
  log_err("esp_wifi_set_promiscuous", esp_wifi_set_promiscuous(true));
  esp_wifi_set_promiscuous_rx_cb(&wifi_promiscuous_cb);
  log_err("esp_wifi_set_max_tx_power", esp_wifi_set_max_tx_power(82));
}

void setup() {
  Serial.begin(LOG_BAUD);
  delay(200);
  Serial.println("\n100 SSID EXTREME MULTI-AP SYSTEM\n");
  gen_fixed_macs();
  for (int i=0;i<SSID_COUNT;i++) last_tx[i]=0;
  for (int i=0;i<RECENT_PROBE_CACHE;i++) {
    memset(recent_probes[i], 0, 6);
    last_probe_time[i] = 0;
  }
  setup_wifi_raw();
  Serial.printf("%d SSIDs broadcasting\n", SSID_COUNT);
  Serial.printf("Beacon rotation: %d SSIDs per cycle\n", SSIDS_PER_CYCLE);
  Serial.printf("Probe response delay: 2ms\n");
  Serial.printf("Deduplication cache: 2s\n");
  Serial.printf("Queue size: %d\n\n", PROBE_QUEUE_SIZE);
}

void loop() {
  uint8_t frame[600];
  uint32_t now = millis();
  for (int cycle = 0; cycle < SSIDS_PER_CYCLE; cycle++) {
    int i = (beacon_rotation_idx + cycle) % SSID_COUNT;
    if ((int32_t)(now - last_tx[i]) < BEACON_PERIOD_MS) continue;
    for (int b=0; b<BURST_COUNT; b++) {
      int flen = build_beacon(frame, sizeof(frame), ssids[i], macs[i], CHANNEL);
      if (flen <= 0) break;
      esp_err_t tx = esp_wifi_80211_tx(WIFI_IF_AP, frame, flen, false);
      if (tx == ESP_OK) total_beacons_sent++;
      delay(BURST_INTERVAL_MS);
    }
    last_tx[i] = now;
  }
  beacon_rotation_idx = (beacon_rotation_idx + SSIDS_PER_CYCLE) % SSID_COUNT;
  while (probe_q_head != probe_q_tail) {
    probe_event ev;
    memcpy(&ev, &probe_q[probe_q_head], sizeof(ev));
    probe_q_head = (probe_q_head + 1) % PROBE_QUEUE_SIZE;
    if (is_recent_probe(ev.addr)) {
      duplicate_probes_blocked++;
      continue;
    }
    uint32_t start_time = millis();
    int success_count = 0;
    for (int i=0; i<SSID_COUNT; i++) {
      int plen = build_probe_response(frame, sizeof(frame), ssids[i], macs[i], ev.addr, CHANNEL);
      if (plen <= 0) continue;
      esp_err_t tx = esp_wifi_80211_tx(WIFI_IF_AP, frame, plen, true);
      if (tx == ESP_OK) { success_count++; total_probes_sent++; }
      delay(PROBE_RESPONSE_DELAY_MS);
    }
    uint32_t elapsed = millis() - start_time;
    add_to_recent_probes(ev.addr);
  }
  if (now - last_stats_print > 15000) {
    Serial.printf("\nBeacons sent: %lu | Probes sent: %lu | Duplicates blocked: %lu | Uptime: %lu sec\n",
      total_beacons_sent, total_probes_sent, duplicate_probes_blocked, now/1000);
    last_stats_print = now;
  }
  delay(1);
}

/* rt/reuse.h: reuse-distance profile of the C build (tools/reuse.sh; measurement only).
   Every load and store of the program goes through the six macros below.  One cache line in 2^RSH is
   followed (chosen by a hash of its address); for each access to such a line the number of DISTINCT
   followed lines touched since its last access, times 2^RSH * 64 bytes, estimates the size of the
   smallest LRU cache in which the access hits.  The result does not depend on the machine's load.  */
#include <stdio.h>
#include <string.h>
#ifndef RSH
#define RSH 8
#endif
#define RU_G (1ull << 30)
#define RU_GLOB (64 * RU_G)
#define RU_HN (1u << 22)
#define RU_TN (1u << 23)
static u64 ru_key[RU_HN]; static uint32_t ru_last[RU_HN]; static int32_t ru_fw[RU_TN + 1];
static uint32_t ru_slot[RU_TN + 1]; static uint32_t ru_now, ru_live;
static const char *ru_name[80]; static int ru_nn; static u64 ru_cnt[80][12], ru_acc;
static void ru_add(uint32_t i, int d) { for (; i <= RU_TN; i += i & -i) ru_fw[i] += d; }
static int32_t ru_sum(uint32_t i) { int32_t s = 0; for (; i; i -= i & -i) s += ru_fw[i]; return s; }
static int ru_id(const char *n) { for (int i = 0; i < ru_nn; i++) if (!strcmp(ru_name[i], n)) return i; ru_name[ru_nn] = n; return ru_nn++; }
static const struct { const char *n; u64 off; int sh; } ru_tab[] = {
  {"T_VT",0x1180,3},{"T_FT",0x11C0,3},{"T_EV",0x1200,4},{"T_TYT",0x1240,4},{"T_TYI",0x1C00,4},
  {"T_POS",0x1280,4},{"T_NEG",0x12C0,4},{"T_GUARD",0x1300,4},{"T_CHKM",0x1340,4},{"T_PX",0x1380,4},{"T_TYO",0x13C0,4},
  {"T_FAR",0x1400,4},{"T_SUB",0x1440,4},{"T_LINST",0x10C0,4},{"T_LSINST",0x1100,4},{"T_LV",0x1000,4},{"T_LL",0x1040,3},
  {"T_INST",0x1080,4},{"T_LVEQ",0x1140,4},{"T_FE_NAME",0x1800,3} };
static const struct { int a, b; const char *n; } ru_st[] = {
 {1,2,"spines"},{2,4,"value aux"},{4,8,"value rows"},{8,16,"node masks"},{16,32,"frames"},{32,64,"node rows"},{64,65,"globals"},
 {65,81,"input"},{81,85,"levels"},{85,86,"level list idx"},{86,87,"level list pool"},{87,88,"instances"},{88,92,"constant rows"},
 {92,96,"constant index"},{96,97,"CX pool"},{97,98,"rules"},{98,99,"CVB"},{99,101,"node hash"},{101,131,"front-end stores"},
 {131,133,"wide masks"},{133,134,"far cells"},{134,138,"scratch stack"},{138,139,"leaf + frame cache"},{139,143,"misc"} };
static int ru_cls(u64 a) {
  for (unsigned i = 0; i < sizeof ru_tab / sizeof *ru_tab; i++) {
    u64 *d = (u64*)(uintptr_t)(RU_GLOB + ru_tab[i].off); if (!d[0]) continue;
    u64 lo = d[0] < d[5] ? d[0] : d[5], hi = d[0] < d[5] ? d[5] : d[0];
    if (a >= lo && a < hi + (hi - lo)) return ru_id(ru_tab[i].n); }
  for (unsigned i = 0; i < sizeof ru_st / sizeof *ru_st; i++) if (a >= ru_st[i].a * RU_G && a < ru_st[i].b * RU_G) return ru_id(ru_st[i].n);
  return ru_id("other"); }
static int ru_cmp(const void *a, const void *b) { uint32_t x = ru_last[*(uint32_t*)a], y = ru_last[*(uint32_t*)b]; return x < y ? -1 : x > y; }
static void __attribute__((noinline)) ru_hit(u64 line) {
  if (ru_now == RU_TN) {  /* renumber the times of the live lines */
    static uint32_t ord[RU_HN]; uint32_t n = 0;
    for (uint32_t i = 0; i < RU_HN; i++) if (ru_key[i]) ord[n++] = i;
    qsort(ord, n, 4, ru_cmp); memset(ru_fw, 0, sizeof ru_fw); ru_now = 0;
    for (uint32_t i = 0; i < n; i++) { ru_last[ord[i]] = ++ru_now; ru_add(ru_now, 1); } }
  uint32_t s = (uint32_t)((line * 0xD6E8FEB86659FD93ull) >> 42); int b;
  while (ru_key[s] && ru_key[s] != line) s = (s + 1) & (RU_HN - 1);
  if (!ru_key[s]) { ru_key[s] = line; if (++ru_live > RU_HN / 2) { fprintf(stderr, "reuse: table full\n"); exit(9); } b = 11; }
  else { uint32_t t = ru_last[s]; if (t == ru_now) { ru_cnt[ru_cls(line << 6)][0]++; return; }
    double mb = (double)((int32_t)ru_live - ru_sum(t)) * (64 << RSH) / 1048576.0; ru_add(t, -1);
    static const double lim[] = {1, 4, 8, 16, 32, 64, 96, 192, 384, 768}; for (b = 0; b < 10 && mb >= lim[b]; b++); }
  ru_last[s] = ++ru_now; ru_add(ru_now, 1); ru_cnt[ru_cls(line << 6)][b]++; }
static inline __attribute__((always_inline)) u64 ru(u64 a) { u64 l = a >> 6; if (__builtin_expect(((l * 0x9E3779B97F4A7C15ull) >> (64 - RSH)) == 0, 0)) ru_hit(l); return a; }
static void __attribute__((destructor)) ru_out(void) {
  static const char *h[] = {"<1M","<4M","<8M","<16M","<32M","<64M","<96M","<192M","<384M","<768M",">768M","first"};
  fprintf(stderr, "REUSE %-20s", "store (M accesses)"); for (int i = 0; i < 12; i++) fprintf(stderr, " %8s", h[i]); fprintf(stderr, "\n");
  u64 t[12] = {0};
  for (int s = 0; s < ru_nn; s++) { fprintf(stderr, "REUSE %-20s", ru_name[s]);
    for (int i = 0; i < 12; i++) { t[i] += ru_cnt[s][i]; fprintf(stderr, " %8.2f", (double)(ru_cnt[s][i] << RSH) / 1e6); } fprintf(stderr, "\n"); }
  fprintf(stderr, "REUSE %-20s", "TOTAL"); for (int i = 0; i < 12; i++) fprintf(stderr, " %8.2f", (double)(t[i] << RSH) / 1e6); fprintf(stderr, "\n"); }
#define LD(a) (*(u64*)(uintptr_t)ru(a))
#define LD32(a) ((u64)*(uint32_t*)(uintptr_t)ru(a))
#define LD8(a) ((u64)*(uint8_t*)(uintptr_t)ru(a))
#define ST(a,v) (*(u64*)(uintptr_t)ru(a) = (v))
#define ST32(a,v) (*(uint32_t*)(uintptr_t)ru(a) = (uint32_t)(v))
#define ST8(a,v) (*(uint8_t*)(uintptr_t)ru(a) = (uint8_t)(v))

/* Front-end FFI of the nm-pancake M0 prototype (trusted, unverified).
     @bigparse(str, len, p, 16)   decimal digits -> p[0] tag (0 small, 1 bignum), p[1] value / bignum id
     @big(0, op, p, 48)           Nat arithmetic, see below
     @feopt(0, 0, a, 16)          a[0] = NM_KEEP_GOING set, a[1] = NM_FE_NAMES set (environment)
     @ferel(0, 0, a, n)           give the input pages in [a, a + n) back (see below)
     @femsg(0, what, a, 32)       what 1: "NMFE begin <kind> <name>"; 2: "NMFE fail ..."; a = name id, kind, code, record
   Bignums are GMP integers behind canonical ids (equal numbers, equal ids; a value below 2^32 is
   never a bignum); ids are never freed.  A TRUSTED shortcut of M0: the arithmetic is GMP's. */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <sys/mman.h>

#define GIB 0x40000000UL
#define GLOB (64 * GIB)
/* must agree with src/00_defs.pk and fe/0defs.pkt */
#define INB (GLOB + 1 * GIB)
#define LVB (INB + 16 * GIB)
#define LLIB (LVB + 4 * GIB)
#define LLB (LLIB + 1 * GIB)
#define INSB (LLB + 1 * GIB)
#define CIB (INSB + 1 * GIB)
#define CXB (CIB + 8 * GIB)
#define RLB (CXB + 1 * GIB)
#define CVB (RLB + 1 * GIB)
#define NHCB (CVB + 1 * GIB)
#define FEB (NHCB + 2 * GIB)
#define FE_NMR (FEB + 7 * GIB)
#define FE_ST (GLOB + 0x1900)

/* fepos: the fold position (in the released checker's order) of a record the engine has checked.
   NM_POSFILE=file: the positions are written there at exit, one per line (the hybrid driver gives the
   file to the released checker's process, which then leaves those value records unchecked). */
static uint64_t *pos_v; static unsigned long pos_n, pos_cap;
void ffifepos(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen; (void)alen;
  if (pos_n == pos_cap) { pos_cap = pos_cap ? 2 * pos_cap : 4096; pos_v = realloc(pos_v, pos_cap * 8); if (!pos_v) exit(3); }
  memcpy(&pos_v[pos_n++], a, 8);
}
void fe_pos_write(void) {
  const char *f = getenv("NM_POSFILE"); if (!f) return;
  FILE *o = fopen(f, "w"); if (!o) { perror("NM_POSFILE"); exit(3); }
  for (unsigned long i = 0; i < pos_n; i++) fprintf(o, "%lu\n", (unsigned long)pos_v[i]);
  fclose(o);
}
void ffifeopt(unsigned char *c, long clen, unsigned char *a, long alen) {
  uint64_t v[2]; (void)c; (void)alen;
  if (clen == 1) { v[0] = getenv("NM_XOTEST") ? strtoul(getenv("NM_XOTEST"), 0, 10) : 0; memcpy(a, v, 8); return; }   /* self-test of src/60_xo.pk */
  v[0] = getenv("NM_KEEP_GOING") != NULL; v[1] = getenv("NM_FE_NAMES") != NULL;
  memcpy(a, v, 16);
}
/* @ferel(0, 0, a, n): the whole pages of [a, a + n) of the input mapping are dropped from memory
   (a private file mapping that is never written: a later read faults them in again) */
void ffiferel(unsigned char *c, long clen, unsigned char *a, long alen) {
  uintptr_t lo = ((uintptr_t)a + 4095) & ~4095UL, hi = ((uintptr_t)a + (unsigned long)alen) & ~4095UL;
  (void)c; (void)clen;
  if (lo < hi) madvise((void *)lo, hi - lo, MADV_DONTNEED);
}
/* the dotted name of a name id, from the front end's name records (16 B: prefix | len << 32, address) */
static void put_name(FILE *f, uint64_t id, int depth) {
  if (id == 0 || depth > 4096) return;
  uint64_t *r = (uint64_t *)(FE_NMR + (id << 4));
  uint64_t pre = r[0] & 0xFFFFFFFFUL, len = r[0] >> 32, x = r[1] & 0xFFFFFFFFFFFFUL;
  if (pre) { put_name(f, pre, depth + 1); fputc('.', f); }
  if (len == 0xFFFFFFFFUL) fprintf(f, "%lu", x); else fwrite((void *)x, 1, len, f);
}
void ffifemsg(unsigned char *c, long what, unsigned char *a, long alen) {
  static const char *kn[8] = {"?", "opaque", "def", "theorem", "inductive", "ctor", "rec", "?"};
  uint64_t v[4]; (void)c; (void)alen; memcpy(v, a, 32);
  if (what == 3) { fprintf(stderr, "NMFE end %lu ", v[2]); put_name(stderr, v[0], 0); fputc('\n', stderr); return; }
  fprintf(stderr, what == 1 ? "NMFE begin %s " : "NMFE fail %s ", kn[v[1] & 7]);
  put_name(stderr, v[0], 0);
  if (what == 1) fputc('\n', stderr); else fprintf(stderr, " code %lu record %lu\n", v[2], v[3]);
}

/* ---- NM_FE_DUMP=file: at exit, one line per installed constant with structural hashes of its terms,
   for tests/refdump.py (an independent derivation of the same data from the export). */
#define N0 0x80000000UL
#define G_NDN (GLOB + 8)
#define G_NAMEN (GLOB + 48)
#define FE_BLI (FEB + 17 * GIB)
static uint64_t mix(uint64_t h, uint64_t v) { h = (h ^ v) * 0x9E3779B97F4A7C15ULL; return h ^ (h >> 32); }
static uint32_t ld32(uint64_t a) { return *(uint32_t *)a; }
static uint8_t ld8(uint64_t a) { return *(uint8_t *)a; }
static uint64_t *nh, *lh, *eh;
static uint64_t llh(uint32_t ls) {
  uint64_t off = ld32(LLIB + ((uint64_t)ls << 4)), n = ld32(LLIB + ((uint64_t)ls << 4) + 4), h = 5 + n;
  for (uint64_t k = 0; k < n; k++) h = mix(h, lh[ld32(LLB + ((off + k) << 2))]);
  return h;
}
static uint64_t nlh(uint32_t ls) {   /* a list of names */
  uint64_t off = ld32(LLIB + ((uint64_t)ls << 4)), n = ld32(LLIB + ((uint64_t)ls << 4) + 4), h = 5 + n;
  for (uint64_t k = 0; k < n; k++) h = mix(h, nh[ld32(LLB + ((off + k) << 2))]);
  return h;
}
static void fe_dump(const char *path) {
  FILE *f = fopen(path, "w"); if (!f) return;
  uint64_t nn = *(uint64_t *)G_NAMEN, nl = *(uint64_t *)(GLOB + 16), ne = *(uint64_t *)G_NDN - N0;
  nh = calloc(nn + 1, 8); lh = calloc(nl + 1, 8); eh = calloc(ne + 1, 8);
  nh[0] = 1;
  for (uint64_t i = 1; i < nn; i++) {
    uint64_t *r = (uint64_t *)(FE_NMR + (i << 4)), pre = r[0] & 0xFFFFFFFFUL, len = r[0] >> 32, x = r[1] & 0xFFFFFFFFFFFFUL;
    if (len == 0xFFFFFFFFUL) nh[i] = mix(mix(nh[pre], 0x4E), x);
    else { uint64_t h = mix(nh[pre], 0x53); for (uint64_t k = 0; k < len; k++) h = mix(h, ((uint8_t *)x)[k]); nh[i] = h; }
  }
  lh[0] = 2;
  for (uint64_t i = 1; i < nl; i++) {
    uint64_t a = ld32(LVB + (i << 4)), b = ld32(LVB + (i << 4) + 4), t = ld8(LVB + (i << 4) + 8);
    if (t == 1) lh[i] = mix(mix(3, 1), lh[a]);
    else if (t == 4) lh[i] = mix(mix(3, 4), nh[a]);
    else lh[i] = mix(mix(mix(3, t), lh[a]), lh[b]);
  }
  #define EH(x) eh[(x) - N0]
  for (uint64_t n = N0 + 1; n < N0 + ne; n++) {
    uint64_t a = ld32(n << 4), b = ld32((n << 4) + 4), c = ld32((n << 4) + 8), t = ld8((n << 4) + 12), h = mix(7, t);
    switch (t) {
    case 1: h = mix(h, a); break;
    case 2: h = mix(h, lh[a]); break;
    case 3: h = mix(mix(h, nh[a]), llh(b)); break;
    case 4: case 5: case 6: h = mix(mix(h, EH(a)), EH(b)); break;
    case 7: h = mix(mix(mix(h, EH(a)), EH(b)), EH(c)); break;
    case 8: { char d[24]; int m = snprintf(d, sizeof d, "%lu", a); for (int k = 0; k < m; k++) h = mix(h, (uint8_t)d[k]); break; }
    case 9: { /* a = the id of the digit string (a root name component) */
      uint64_t *nr = (uint64_t *)(FE_NMR + ((uint64_t)a << 4)); uint64_t len = nr[0] >> 32; const uint8_t *d = (const uint8_t *)(nr[1] & 0xFFFFFFFFFFFFUL);
      h = mix(7, 8); for (uint64_t k = 0; k < len; k++) h = mix(h, d[k]); break; }
    case 10: case 11: { uint64_t bp = *(uint64_t *)(FE_BLI + (a << 3)), m = ld32(bp); for (uint64_t k = 0; k < m; k++) h = mix(h, ld32(bp + 8 + (k << 2))); break; }
    case 12: h = mix(mix(mix(h, nh[a]), c), EH(b)); break;
    }
    eh[n - N0] = h;
  }
  for (uint64_t c = 1; c < nn; c++) {
    uint64_t r = CIB + ((uint64_t)ld32(CIB + 4 * GIB + (c << 2)) << 7); unsigned kind = ld8(r);
    if (!kind) continue;
    put_name(f, c, 0);
    uint32_t rs = ld32(r + 24), val = ld32(r + 8);
    fprintf(f, "\tk%u f%u nlps=%u lps=%016lx ar=%u rs=%016lx ty=%016lx val=%016lx rank=%lu", kind, ld8(r + 1), ld32(r + 16), nlh(ld32(r + 12)),
            ld32(r + 20), rs == 0xFFFFFFFFu ? 0UL : lh[rs], EH(ld32(r + 4)), val ? EH(val) : 0UL, *(uint64_t *)(r + 56));
    if (kind == 4) {
      fprintf(f, " np=%u nidx=%u ctors=", ld32(r + 28), ld32(r + 32));
      for (uint32_t k = 0; k < ld32(r + 68); k++) { fputc(k ? ',' : '[', f); put_name(f, ld32(CXB + ((uint64_t)(ld32(r + 64) + k) << 2)), 0); }
      fputc(']', f);
      if (ld8(r + 1) & 16) {
        fprintf(f, " tbl="); put_name(f, ld32(r + 80), 0);
        fprintf(f, ",%u,%u,%016lx", ld32(r + 84), ld32(r + 88), nlh(ld32(r + 92)));
        for (uint32_t k = 0; k < ld32(r + 96); k++) fprintf(f, ",%016lx", EH(ld32(CXB + ((uint64_t)(ld32(r + 100) + k) << 2))));
      }
    } else if (kind == 5) {
      fprintf(f, " cnp=%u cnf=%u induct=", ld32(r + 36), ld32(r + 40)); put_name(f, ld32(r + 44), 0);
    } else if (kind == 6) {
      fprintf(f, " mi=%u rp=%u rules=", ld32(r + 48), ld32(r + 52));
      for (uint32_t k = 0; k < ld32(r + 76); k++) {
        uint64_t q = RLB + ((uint64_t)(ld32(r + 72) + k) << 5); uint32_t body = ld32(q + 8), fire = ld32(q + 12);
        fputc('(', f); put_name(f, ld32(q), 0);
        fprintf(f, ",%u,%016lx,%u", ld32(q + 4), body ? EH(body) : 0UL, fire);
        if (fire) { fprintf(f, ",%016lx", llh(ld32(q + 16))); for (uint32_t j = 0; j < ld32(q + 24); j++) fprintf(f, ",%016lx", EH(ld32(CXB + ((uint64_t)(ld32(q + 20) + j) << 2)))); }
        fputc(')', f);
      }
    }
    fputc('\n', f);
  }
  fclose(f);
}
void fe_exit_hook(void) {
  if (getenv("NM_FE_DUMP")) fe_dump(getenv("NM_FE_DUMP"));
  static const char *lab[] = {"exprs", "names+1", "levels+1", "records", "checked", "trusted", "failed", "hc_hits",
    "derived_nodes", "psets", "pset_unions", "ok_walk_nodes", "blobs+1", "I_frontdoor", "I_nm", "I_trusted",
    "I_all", "inductives", "special", "lines", "nodes_made", "deferred"};
  uint64_t *s = (uint64_t *)FE_ST;
  for (unsigned i = 0; i < sizeof lab / sizeof *lab; i++) fprintf(stderr, "FE %-14s %lu\n", lab[i], s[i]);
  fprintf(stderr, "FE %-14s %lu\n", "I_ingest", s[16] - s[13] - s[14] - s[15]);
}

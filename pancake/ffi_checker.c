/* The C side of the checker (pancake/checker.pnk).

   Pancake's memory (`@base`) is mapped at the fixed address PNK_BASE, so the layout the
   proofs fix (absolute heap, environment and memo addresses) is the run-time layout.

   FFI calls `@name(c, clen, a, alen)` become `ffiname(c, clen, a, alen)`:
     read  : the whole of stdin into a[0..alen): bytes 0..7 hold its length n (little-endian),
             the input follows from byte 8. An input that does not fit gets the length
             2^64-1, which the program's guard rejects (no verdict).
     readpins: the pin file (con-leche's Nat-operation pins, pins/pins.ndjson, or the file named by
             $CONPANQUEQUE_PINS) into a[0..alen), with read's length header; a missing file has
             length 0 (no pin set: the division family then declines, as at pins []).
     release: no bytes in or out (both lengths 0); called once per declaration record, it gives the
             kernel back the all-zero pages of the emptied memo/cache tables (see ffirelease below).
     reject: the program's rejecting exit (any failed check or exhausted resource); prints
             "reject" and exits 1.  The accepting exit is `main` returning (cml_exit(0)).
   Any other end (out of fuel, out of space, a rejected record) is not an acceptance. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#define PNK_BASE ((void *)0x100000000UL)

extern void *cml_heap, *cml_stack, *cml_stackend;
extern char cake_codebuffer_begin, cake_codebuffer_end;
extern void cml_main(void);

void ffiread(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen;
  if (alen < 16) exit(4);
  unsigned long cap = (unsigned long)alen - 8, n = 0;
  int ch;
  while ((ch = getchar()) != EOF) {
    if (n == cap) { n = ~0UL; break; }
    a[8 + n++] = (unsigned char)ch;
  }
  memcpy(a, &n, 8);
}

void ffireadpins(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen;
  if (alen < 16) exit(4);
  const char *path = getenv("CONPANQUEQUE_PINS");
  if (!path) path = "pins/pins.ndjson";
  unsigned long cap = (unsigned long)alen - 8, n = 0;
  FILE *f = fopen(path, "rb");
  if (f) {
    int ch;
    while ((ch = fgetc(f)) != EOF) {
      if (n == cap) { n = ~0UL; break; }
      a[8 + n++] = (unsigned char)ch;
    }
    fclose(f);
  }
  memcpy(a, &n, 8);
}

void ffiaccept(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen; (void)a; (void)alen;
  printf("accept\n");
  fflush(stdout);
  exit(0);
}

/* The runtime calls cml_exit(0) when `main` returns: the program's accepting exit (the
   proofs' `main_verdict` is about a returning `main`).  Any other code is a runtime failure. */
/* release: the declaration fold calls `@release(0, 0, 0, 0)` once per record.  In the proofs'
   semantics it reads and writes no bytes (both lengths are 0), so it leaves memory as it was.  Here it
   gives back to the kernel the pages of the memo and cache regions' slot arrays, and of the scratch
   tier's store tables' slot arrays, that read all zero (the tables are emptied between records, the
   scratch tier when a value record ends, and an emptied slot is 0): MADV_DONTNEED on a private
   anonymous page makes it read zero again, so a page that is zero before the call reads the same
   after it.  Only pages checked to be zero here are released, whatever the program's state: the call
   never changes a value the program can read.  The scan costs time in proportion to the regions'
   page tables, so it runs only when the time since the previous scan is at least 50 times that
   scan's own cost (at most about 2% of the run).  PNK_RELEASE=0 turns it off. */
#include <time.h>
#include <unistd.h>
/* The layout's constants (ConPanqueque/Code/Layout.lean): base, band width TW, memo bands from M0,
   each table's slot array 8 * gN bytes from offset 24 (after the count, key-heap top and live-mask words). */
#define REL_BASE 0x100000000UL
#define REL_TW (1UL << 33)
#define REL_M0 ((1UL << 24) + 38 * REL_TW)
#define REL_SLOTS (8UL << 27)
#define REL_NREG 35          /* the memo, cache and mode-memo regions; not envM/tblM */
#define REL_T0 (1UL << 24)   /* the store bands: kind k, tier t at T0 + (2k + t) * TW */
#define REL_NSCR 19          /* the scratch tier's store tables (tier 1), emptied when a value record ends */
static double rel_now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
static double rel_next = 0, rel_cost = 0; static int rel_off = -1; static unsigned char *rel_vec;
static int page_zero(const unsigned long *p) { for (int i = 0; i < 512; i++) if (p[i]) return 0; return 1; }
void ffirelease(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen; (void)a; (void)alen;
  if (rel_off < 0) { const char *e = getenv("PNK_RELEASE"); rel_off = e && e[0] == '0'; }
  if (rel_off) return;
  double t0 = rel_now();
  if (t0 < rel_next) return;
  const unsigned long pg = 4096, np = REL_SLOTS / pg;
  if (!rel_vec) rel_vec = malloc(np + 1);
  if (!rel_vec) return;
  for (unsigned long r = 0; r < REL_NREG + REL_NSCR; r++) {
    /* r < REL_NREG: memo region r; then the scratch tier's store table of kind r - REL_NREG */
    unsigned long band = r < REL_NREG ? REL_M0 + r * REL_TW : REL_T0 + (2 * (r - REL_NREG) + 1) * REL_TW;
    unsigned long lo = (REL_BASE + band + 24 + pg - 1) & ~(pg - 1); /* whole pages inside the slots */
    if (mincore((void *)lo, (np - 1) * pg, rel_vec) != 0) continue;
    unsigned long run = 0, n = 0;
    for (unsigned long i = 0; i <= np - 1; i++) {
      int z = i < np - 1 && (rel_vec[i] & 1) && page_zero((const unsigned long *)(lo + i * pg));
      if (z) { if (!n) run = i; n++; }
      else if (n) { madvise((void *)(lo + run * pg), n * pg, MADV_DONTNEED); n = 0; }
    }
  }
  double t1 = rel_now();
  rel_cost = t1 - t0; rel_next = t1 + 50 * rel_cost;
}

/* The program's rejecting exit (`hang`): a record failed, or a resource ran out. */
void ffireject(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen; (void)a; (void)alen;
  printf("reject\n");
  fflush(stdout);
  exit(1);
}

void cml_exit(int arg) {
  fflush(stdout);
  if (arg == 0) { printf("accept\n"); fflush(stdout); exit(0); }
  fprintf(stderr, "cml_exit(%d)\n", arg);
  exit(arg);
}
void cml_err(int arg) { cml_exit(arg); }
void cml_clear(void) { __builtin___clear_cache(&cake_codebuffer_begin, &cake_codebuffer_end); }

static unsigned long env_mib(const char *name, unsigned long dflt) {
  const char *s = getenv(name);
  return s ? strtoul(s, NULL, 10) : dflt;
}

/* The layout's extent (ConPanqueque/Code/Layout.lean, `SZ = H0 + 8 * HNw` bytes past PNK_BASE):
   16 MiB of descriptors, 75 table/memo bands of TW = 8 GiB, an 8 GiB environment heap, the persistent
   app table's 64 GiB band and a 256 GiB value heap: 950288 MiB.  The default maps that plus 1 GiB of slack.  MAP_NORESERVE
   reserves no memory up front (only touched pages count), and fresh anonymous pages read zero,
   as the proofs' initial memory (`InitMem`) assumes. */
#define PNK_LAYOUT_MIB 950288UL

int main(void) {
  const unsigned long mib = 1024UL * 1024UL;
  unsigned long mem = env_mib("PNK_MEM_SIZE", PNK_LAYOUT_MIB + 1024) * mib;
  unsigned long stack = env_mib("PNK_STACK_SIZE", 1024) * mib;
  char *m = mmap(PNK_BASE, mem + stack, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_FIXED_NOREPLACE, -1, 0);
  if (m == MAP_FAILED || m != PNK_BASE) { perror("mmap"); return 3; }
  cml_heap = m;
  cml_stack = m + mem;
  cml_stackend = m + mem + stack;
  cml_main();
  return 1; /* main returned without accepting */
}

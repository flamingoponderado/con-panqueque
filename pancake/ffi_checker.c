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
     decline: the program's declining exit (an axiom con-leche declines: `declineHang`,
             ConPanqueque/T/Decl/Axiom.lean); prints "declined" and exits 2, the arena's code.
     spawn, claim: the worker pool, called only by the pool program (checker_pool.pnk); see below.
   Any other end (out of fuel, out of space, a rejected record) is not an acceptance. */
#define _GNU_SOURCE /* memmem */
#include <stdio.h>
#include <unistd.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>

#define PNK_BASE ((void *)0x100000000UL)

extern void *cml_heap, *cml_stack, *cml_stackend;
extern char cake_codebuffer_begin, cake_codebuffer_end;
extern void cml_main(void);

/* Read the whole stream into buf: the byte count, or ~0 if it holds more than cap bytes. */
static unsigned long read_all(FILE *f, unsigned char *buf, unsigned long cap) {
  unsigned long n = 0;
  while (n < cap) {
    size_t r = fread(buf + n, 1, cap - n, f);
    if (r == 0) return n;
    n += r;
  }
  return getc(f) == EOF ? n : ~0UL;
}

/* A regular file on stdin is mapped over the buffer instead of copied into it (MAP_PRIVATE: the program's
   stores into the buffer stay its own).  The buffer then reads exactly as after the copy -- the file's bytes,
   and zeros from there to the end of the last page, as fresh memory reads -- but its pages are the file's
   cached pages, which the kernel can drop and read again, where the copy was memory of the process's own
   (6.7 GB for a Mathlib export).  This needs the buffer's first byte on a page boundary (the program reads
   into heap cell j0F, placed for it: ConPanqueque/Start/InitCtx.lean) and the descriptor at offset 0;
   otherwise, and with PNK_NOMAP set, the input is copied as before.  A mapped file must not change while
   the checker runs (docs/SOUNDNESS.md): the proofs take the buffer's content as what the read returned. */
static int map_input(unsigned char *p, unsigned long cap, unsigned long *n) {
  struct stat st;
  if (getenv("PNK_NOMAP") || ((unsigned long)p & 4095UL)) return 0;
  if (fstat(0, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size <= 0) return 0;
  if ((unsigned long)st.st_size > cap || lseek(0, 0, SEEK_CUR) != 0) return 0;
  void *m = mmap(p, (size_t)st.st_size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_FIXED, 0, 0);
  if (m != (void *)p) { perror("mmap input"); exit(3); }
  *n = (unsigned long)st.st_size;
  return 1;
}

void ffiread(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen;
  if (alen < 16) exit(4);
  unsigned long cap = (unsigned long)alen - 8;
  unsigned long n;
  if (!map_input(a + 8, cap, &n)) n = read_all(stdin, a + 8, cap);
  memcpy(a, &n, 8);
}

/* Which pin file the input needs: 0 none, k = 1..PIN_LEVELS the partial file `<pins>.k`, PIN_FULL the whole
   one.  con-leche consults the pins only when it checks a definition named in `natDivModNames` (Nat.div,
   Nat.mod, Nat.gcd, Nat.land, Nat.lor, Nat.xor, Nat.shiftLeft, Nat.shiftRight; ConLeche/Kernel/CheckDecl.lean),
   and then only that operation's own, so the file has to cover the operations whose names the input has.
   It consults the string certificates' pins only at `String`, `String.ofList` and `Char.ofNat`: an input naming
   `String` or `Char.ofNat` gets the whole file.
   Partial file k covers the operations of level <= k below (scripts/gen_pin_records.py, LEVELS).
   The scan reads the name lines as lean4export writes them, `{"in":N,"str":{"pre":P,"str":"S"}}`, or with a space after each colon and comma; anything it
   does not recognise counts as needing the whole file: an input that is not a regular file or is large, one
   not marked as lean4export's or whose first name line looks different, two names `Nat` or `Char`, and a `\u00xx` escape
   in a name (the only `\u` escapes that can spell one of these ASCII names).
   This is not part of the proofs: they hold for whatever bytes the pin read returns, and an empty pin file
   parses and decodes to no pin sets.  A wrong choice here could only make the checker refuse. */
#define PIN_LEVELS 5
#define PIN_FULL (PIN_LEVELS + 1)
#define PIN_SCAN_MAX (32UL << 20)
static int pin_level_of(const char *s, size_t n) {
  static const struct { const char *s; int level; } ops[] = {
    { "shiftLeft", 1 }, { "shiftRight", 1 }, { "div", 2 }, { "mod", 3 }, { "gcd", 4 }, { "land", 5 },
    { "lor", PIN_FULL }, { "xor", PIN_FULL } };
  for (unsigned i = 0; i < sizeof ops / sizeof ops[0]; i++)
    if (n == strlen(ops[i].s) && memcmp(s, ops[i].s, n) == 0) return ops[i].level;
  return 0;
}
static int scan_pin_level(const char *m, size_t len) {
  /* the two styles exports come in: no spaces, or one after each colon and comma */
  static const struct { const char *meta, *in, *mark, *mid; } styles[2] = {
    { "\"name\":\"lean4export\"", "{\"in\":", ",\"str\":{\"pre\":", ",\"str\":\"" },
    { "\"name\": \"lean4export\"", "{\"in\": ", ", \"str\": {\"pre\": ", ", \"str\": \"" } };
  const char *end = m + len, *nl = memchr(m, '\n', len);
  if (!nl || end - nl < 9) return PIN_FULL;
  int sp = nl[7] == ' ';
  const char *in = styles[sp].in, *mark = styles[sp].mark, *mid = styles[sp].mid;
  size_t inl = strlen(in), markl = strlen(mark), midl = strlen(mid);
  if (!memmem(m, nl - m, styles[sp].meta, strlen(styles[sp].meta)) || memcmp(nl + 1, in, inl) != 0) return PIN_FULL;
  unsigned long nat = 0, chr = 0; /* the indices of the names `Nat` and `Char` */
  int level = 0;
  for (const char *p = m; (p = memmem(p, end - p, mark, markl)) != NULL; ) {
    /* the name's index, the digits before the mark */
    const char *q = p;
    unsigned long id = 0, pre = 0, w = 1;
    while (q > m && q[-1] >= '0' && q[-1] <= '9') { q--; id += w * (unsigned long)(*q - '0'); w *= 10; }
    if (q == p || (size_t)(q - m) < inl || memcmp(q - inl, in, inl) != 0) return PIN_FULL;
    p += markl;
    const char *d = p;
    while (p < end && *p >= '0' && *p <= '9') pre = pre * 10 + (unsigned long)(*p++ - '0');
    if (p == d || (size_t)(end - p) <= midl || memcmp(p, mid, midl) != 0) return PIN_FULL;
    p += midl;
    const char *s = p;
    while (p < end && *p != '"') {
      if (*p == '\\') {
        if (end - p < 6) return PIN_FULL;
        if (p[1] == 'u' && p[2] == '0' && p[3] == '0') return PIN_FULL;
        p++;
      }
      p++;
    }
    if (p >= end) return PIN_FULL;
    size_t n = (size_t)(p - s);
    if (pre == 0) {
      if (n == 3 && memcmp(s, "Nat", 3) == 0) { if (nat) return PIN_FULL; nat = id; }
      if (n == 4 && memcmp(s, "Char", 4) == 0) { if (chr) return PIN_FULL; chr = id; }
      if (n == 6 && memcmp(s, "String", 6) == 0) return PIN_FULL;
    } else if (pre == chr) {
      if (n == 5 && memcmp(s, "ofNat", 5) == 0) return PIN_FULL;
    } else if (pre == nat) {
      int l = pin_level_of(s, n);
      if (l > level) level = l;
      if (level == PIN_FULL) return PIN_FULL;
    }
  }
  return level;
}
static int input_pin_level(void) {
  struct stat st;
  if (fstat(0, &st) != 0 || !S_ISREG(st.st_mode)) return PIN_FULL;
  if (st.st_size == 0) return 0;
  if ((unsigned long)st.st_size > PIN_SCAN_MAX) return PIN_FULL;
  const char *m = mmap(NULL, (size_t)st.st_size, PROT_READ, MAP_PRIVATE, 0, 0);
  if (m == MAP_FAILED) return PIN_FULL;
  int level = scan_pin_level(m, (size_t)st.st_size);
  munmap((void *)m, (size_t)st.st_size);
  return level;
}

static void prefault(unsigned long pins);
void ffireadpins(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen;
  if (alen < 16) exit(4);
  const char *path = getenv("CONPANQUEQUE_PINS");
  if (!path) path = "pins/pins.ndjson";
  unsigned long cap = (unsigned long)alen - 8, n = 0;
  int level = getenv("PNK_ALLPINS") ? PIN_FULL : input_pin_level();
  FILE *f = NULL;
  if (level > 0 && level < PIN_FULL) {
    char part[4096];
    if (snprintf(part, sizeof part, "%s.%d", path, level) < (int)sizeof part) f = fopen(part, "rb");
  }
  if (level > 0 && !f) f = fopen(path, "rb"); /* also when the partial file is missing */
  if (f) {
    n = read_all(f, a + 8, cap);
    fclose(f);
  }
  memcpy(a, &n, 8);
  prefault(n);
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
#define REL_TW (1UL << 35)
#define REL_M0 ((1UL << 24) + 38 * REL_TW)
#define REL_SLOTS (8UL << 27)
#define REL_NREG 35          /* the memo, cache and mode-memo regions; not envM/tblM */
#define REL_T0 (1UL << 24)   /* the store bands: kind k, tier t at T0 + (2k + t) * TW */
#define REL_NSCR 19          /* the scratch tier's store tables (tier 1), emptied when a value record ends */
/* The bands main() asks huge pages for (madvise MADV_HUGEPAGE): the large, randomly accessed tables whose
   page-table walks cost the most -- the instL memo, the two whnfCore mode memos and memo region 19 (1, 17, 18, 19),
   the scratch tier's app, lam and forallE tables (kinds 13, 14, 15) -- plus the persistent app table's band.
   The scratch literal table (kind 17) is there for its key heap: big-Nat arithmetic fills it with gigabytes
   of fresh limbs, and 4 KiB faults were a third of gf3-matrix-product's time (816k faults, 3.25 -> 2.27 s).
   The value heap and the program's stack are advised for the same reason: fewer faults (app-lam 42 -> 28 ms,
   proj-app-lazy-delta -1%).  Huge pages change no value the program reads (fresh pages still read zero).  The instL memo (region 1) is advised at once, even for small inputs:
   it is direct-mapped (2^16 cells now; 2^20 when this was measured), so its hashed inserts touch a fresh 4 KiB
   page nearly every time, and one large declaration can fault in all of it (shift-cascade at 2^20 cells: 11.7k
   faults, 25 -> 15 ms with the advice).  At 2^16 cells the two 1 MiB arrays fit in one huge page each, where
   2^20 cells faulted in 16 huge pages each per run (about 4 ms of kernel time on a 20 ms run).  The open-depth
   cache (memo region 37, REL_OD) has the same direct-mapped 2^16-cell shape and is advised at once too; the
   release loop never visits it (it covers memo regions below REL_NREG only).  The level-substitution cache
   (memo region 5, REL_LP) has the instL cache's shape and is advised at once as well; its hashed-table slots,
   which the release loop visits, are never written. */
#define REL_OD 37
#define REL_LP 5
#define REL_A0 ((1UL << 24) + 76 * REL_TW + 8 * (1UL << 30))
static const unsigned long thp_memo[] = { 1, 17, 18, 19 }, thp_scr[] = { 13, 14, 15, 17 };
static int thp_on, thp_small, thp_front; /* thp_small: the direct-mapped caches were advised at the start;
                                            thp_front: enough free blocks then for prefault to ask for a few */
static int thp_band(unsigned long r) {
  if (!thp_on) return 0;
  for (unsigned i = 0; i < 4; i++) if (r == thp_memo[i] || r == REL_NREG + thp_scr[i]) return 1;
  return 0;
}
/* Inputs below this size get the huge-page advice only once the process has used THP_DELAY_MS of CPU
   time (a one-shot ITIMER_PROF): their tables start small, and the first touch of an advised band can cost
   a 2 MiB allocation (with compaction on a loaded machine), which a very short run should not pay; a long
   run on a small input (deep reduction) gains 5-10% from fewer TLB misses, and 10 ms (was 150) gains 2% more
   on 1-2 s runs without slowing the short ones.  The advice only
   changes how fresh pages are backed, never a value the program reads, so when it lands does not matter. */
#define THP_MIN_INPUT (1UL << 20)
#define THP_DELAY_MS 10
#include <signal.h>
#include <sys/time.h>
static char *thp_mem, *thp_stack;
static unsigned long thp_stack_len;
/* Huge pages help only while the kernel has free 2 MiB blocks.  When memory is fragmented each fault in an
   advised region first tries to compact memory, usually in vain, and that can cost far more than the huge
   pages save (gf3-matrix-product: 4 s without the advice, 12-20 s with it).  So the advice is given only while
   /proc/buddyinfo shows enough free blocks of order >= 9, and thp_tick, every THP_TICK_MS of CPU time, takes it
   back when they run low and gives it again when they return.  An unreadable buddyinfo counts as none free. */
#define THP_LOW 128    /* 2 MiB blocks: below this, stop asking */
#define THP_START 256  /* enough to start asking */
#define THP_HIGH 1024  /* enough to start again after stopping: what is left gets used up fast */
#define THP_TICK_MS 20
#define THP_FEW 64     /* enough for the direct-mapped caches, which take six */
#include <fcntl.h>
#include <signal.h>
#include <sys/time.h>
static unsigned long thp_free_blocks(void) { /* async-signal-safe: open, read, close */
  char b[4096];
  int fd = open("/proc/buddyinfo", O_RDONLY | O_CLOEXEC);
  if (fd < 0) return 0;
  ssize_t n = read(fd, b, sizeof b);
  close(fd);
  unsigned long total = 0;
  for (ssize_t i = 0; i < n; ) { /* a line: Node N, zone NAME c0 c1 ... : c_k free blocks of 2^k pages */
    while (i < n && b[i] != '\n' && !(b[i] == 'z' && i + 4 < n && memcmp(b + i, "zone", 4) == 0)) i++;
    if (i < n && b[i] == 'z') {
      i += 4;
      while (i < n && b[i] == ' ') i++;
      while (i < n && b[i] != ' ' && b[i] != '\n') i++; /* the zone's name */
      for (int k = 0; i < n && b[i] != '\n'; ) {
        if (b[i] < '0' || b[i] > '9') { i++; continue; }
        unsigned long v = 0;
        while (i < n && b[i] >= '0' && b[i] <= '9') v = v * 10 + (unsigned long)(b[i++] - '0');
        if (k >= 9 && k < 20) total += v << (k - 9);
        k++;
      }
    }
    while (i < n && b[i] != '\n') i++;
    i++;
  }
  return total;
}
static void thp_set_small(int advice) {
  madvise(thp_mem + REL_M0 + 1 * REL_TW, REL_TW, advice);
  madvise(thp_mem + REL_M0 + REL_OD * REL_TW, REL_TW, advice);
  madvise(thp_mem + REL_M0 + REL_LP * REL_TW, REL_TW, advice);
}
static void thp_set(int advice) {
  char *m = thp_mem;
  for (unsigned i = 0; i < 4; i++) {
    madvise(m + REL_M0 + thp_memo[i] * REL_TW, REL_TW, advice);
    madvise(m + REL_T0 + (2 * thp_scr[i] + 1) * REL_TW, REL_TW, advice);
  }
  /* the persistent app table, and the value heap right after it */
  madvise(m + REL_A0, (1UL << 36) + (256UL << 30), advice);
  madvise(thp_stack, thp_stack_len, advice);
}
/* thp_on, once set, stays set: the regions may hold huge pages, which the release call must not split. */
static int thp_asking, thp_was;
static void thp_tick(int sig) {
  (void)sig;
  unsigned long n = thp_free_blocks();
  if (thp_asking && n < THP_LOW) {
    thp_set(MADV_NOHUGEPAGE); thp_set_small(MADV_NOHUGEPAGE); thp_asking = 0;
  } else if (!thp_asking && n >= (thp_was ? THP_HIGH : THP_START)) {
    thp_on = 1; thp_was = 1; thp_set(MADV_HUGEPAGE); thp_set_small(MADV_HUGEPAGE); thp_asking = 1;
  }
}
/* Start the ticks (main, and each forked worker: interval timers are not inherited). */
static void thp_arm(void) {
  if (!thp_mem) return;
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = thp_tick;
  sa.sa_flags = SA_RESTART;
  sigemptyset(&sa.sa_mask);
  if (sigaction(SIGPROF, &sa, NULL) != 0) return;
  struct itimerval it;
  memset(&it, 0, sizeof it);
  it.it_value.tv_usec = (thp_on ? THP_TICK_MS : THP_DELAY_MS) * 1000;
  it.it_interval.tv_usec = THP_TICK_MS * 1000;
  setitimer(ITIMER_PROF, &it, NULL);
}
static void thp_advise(char *m, char *stack, unsigned long stack_len) {
  if (getenv("PNK_NOTHP")) return;
  thp_mem = m; thp_stack = stack; thp_stack_len = stack_len;
  unsigned long fr = thp_free_blocks();
  if (fr >= THP_FEW) { thp_set_small(MADV_HUGEPAGE); thp_small = 1; }
  thp_front = fr >= THP_START;
  if (fr >= THP_START) {
    struct stat st;
    if (!(fstat(0, &st) == 0 && S_ISREG(st.st_mode) && (unsigned long)st.st_size < THP_MIN_INPUT)) thp_tick(0);
  }
  thp_arm();
}
/* Prefault what an input of this size is sure to touch, one call per region instead of a trap per 4 KiB page:
   the three direct-mapped caches (memo regions 1, 5, 37: two 1 MiB arrays each, hashed, so all of it is
   touched soon), the first size of the scratch app, lam and literal tables, and the front of the areas that
   fill in order as lines are read, at a fraction of the bytes parsed (the input and the pins) that measured
   runs reach.  Inputs under 256 KiB get only the caches, and only if those were not given huge pages.  Fresh pages still read zero, and a kernel without MADV_POPULATE_WRITE (before 5.14) refuses
   the call and changes nothing.  Called when the pins have been read, before the first line is parsed. */
#ifndef MADV_POPULATE_WRITE
#define MADV_POPULATE_WRITE 23
#endif
/* With THP_START blocks free, an area of at least FRONT_MIN bytes gets huge pages instead: populating costs about
   1 us per 4 KiB page, a whole 2 MiB page about 40-60 us.  The advice covers only the blocks the area lies in, and
   for the value heap its first FRONT_HEAP bytes, faulted as the heap grows (shift-cascade: 898 faults fewer,
   6.9 -> 5.4 ms).  Not needed when thp_tick has already advised the large tables (thp_on). */
#define FRONT_MIN (64UL << 12)
#define FRONT_HEAP (8UL << 20)
static void pop_front(char *p, unsigned long len) {
  const unsigned long huge = 2UL << 20;
  if (thp_front && !thp_on && len >= FRONT_MIN) madvise(p, (len + huge - 1) & ~(huge - 1), MADV_HUGEPAGE);
  else madvise(p, len, MADV_POPULATE_WRITE);
}
#define POP_MIN_INPUT (256UL << 10)
#define POP_MIN_DM (24UL << 10)
#define POP_MAX (32UL << 20)
static void prefault(unsigned long pins) {
  char *m = PNK_BASE;
  struct stat st;
  if (getenv("PNK_NOPOP") || fstat(0, &st) != 0 || !S_ISREG(st.st_mode)) return;
  unsigned long n = (unsigned long)st.st_size;
  if (n < POP_MIN_DM) return;
  int heap = thp_front && !thp_on;
  if (heap) madvise(m + REL_T0 + 81 * REL_TW + (128UL << 20), FRONT_HEAP, MADV_HUGEPAGE);
  if (n < POP_MIN_INPUT && thp_small) return;
  static const unsigned long dm[] = { 1, REL_LP, REL_OD };
  for (unsigned i = 0; i < 3; i++) {
    madvise(m + REL_M0 + dm[i] * REL_TW + (1UL << 30), 257UL << 12, MADV_POPULATE_WRITE);
    madvise(m + REL_M0 + dm[i] * REL_TW + (2UL << 30), 258UL << 12, MADV_POPULATE_WRITE);
  }
  if (n < POP_MIN_INPUT) return;
  static const struct { unsigned long band, off, pages; } fx[] = {
    { 27, 0, 129 }, { 27, 1UL << 30, 56 }, { 27, 3UL << 30, 111 }, { 28, 0, 33 }, { 30, 0, 33 }, { 58, 0, 33 } };
  for (unsigned i = 0; i < sizeof fx / sizeof fx[0]; i++)
    pop_front(m + REL_T0 + fx[i].band * REL_TW + fx[i].off, fx[i].pages << 12);
  static const struct { unsigned long band, off, pct; } sq[] = {
    { 78, 8UL << 30, 75 }, { 76, 8UL << 30, 45 }, { 77, 0, 30 }, { 81, 128UL << 20, 28 }, { 76, 16UL << 30, 18 } };
  for (unsigned i = 0; i < sizeof sq / sizeof sq[0]; i++) {
    if (heap && sq[i].band == 81) continue; /* the value heap, advised above */
    unsigned long len = (n + pins) / 100 * sq[i].pct;
    if (i == 0 && len < n / 100 * 130) len = n / 100 * 130;
    if (len > POP_MAX) len = POP_MAX;
    pop_front(m + REL_T0 + sq[i].band * REL_TW + sq[i].off, len & ~4095UL);
  }
}
static double rel_now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
static double rel_next = 0, rel_cost = 0; static int rel_off = -1; static unsigned char *rel_vec;
static int page_zero(const unsigned long *p) { for (int i = 0; i < 512; i++) if (p[i]) return 0; return 1; }
void ffirelease(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen; (void)a; (void)alen;
  if (rel_off < 0) { const char *e = getenv("PNK_RELEASE"); rel_off = e && e[0] == '0'; }
  if (rel_off) return;
  double t0 = rel_now();
  /* The first call only starts the clock: in a fresh process nothing has been written yet, and the
     mincore scan over every band (~14M pages) would dominate a short run; a run under a second never
     grows enough to need the pages back. */
  if (rel_next == 0) { rel_next = t0 + 1.0; return; }
  if (t0 < rel_next) return;
  const unsigned long pg = 4096, np = REL_SLOTS / pg;
  if (!rel_vec) rel_vec = malloc(np + 1);
  if (!rel_vec) return;
  for (unsigned long r = 0; r < REL_NREG + REL_NSCR; r++) {
    /* r < REL_NREG: memo region r; then the scratch tier's store table of kind r - REL_NREG */
    if (thp_band(r)) continue; /* backed by huge pages (main): a 4 KiB release would split them */
    /* band j (store table (k, tier): j = 2k + tier; memo region i: j = 38 + i) starts 64 (j + 1) bytes past
       its TW boundary (Code/Layout.lean's bandO: a distinct cache set per band) */
    unsigned long j = r < REL_NREG ? 38 + r : 2 * (r - REL_NREG) + 1;
    unsigned long band = REL_T0 + j * REL_TW + 64 * (j + 1);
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
  rel_cost = t1 - t0; rel_next = t1 + 100 * rel_cost;
}


/* ---- The worker pool: called only by the pool program (`checker_pool`, mainBodyPool); the sequential
   program never calls these. ----
   spawn: `@spawn(0, 0, a, 8)`: a[0..8) holds the record count n (little-endian), which the call leaves as
          it is (the program checks the word it reads back is n).  Forks PNK_JOBS - 1 children (default 1:
          no fork).  Every process returns from the call.
   claim: `@claim(0, 0, a, 16)`: once per record position, in increasing order; the k-th call of a process
          is position k.  Writes the answer to a[0..8) — 1: this process checks position k; 0: another
          process does (this one installs a value record's constant, or checks any other record); 2: stop
          (every remaining position is claimed by another process, or a process failed) — and k to a[8..16)
          (the program checks it is its position).
   Positions come from one counter in a MAP_SHARED page, taken with an atomic fetch-and-add once a process
   has passed its previous one, so every position below n is answered 1 by exactly one process unless the
   pool aborts.  The verdict (cml_exit below): the parent accepts only if its own run returned and every
   child exited with status 0; a child that rejects, crashes or is killed makes the parent reject.  The
   proofs assume exactly this of the processes' traces (`ParallelAll`, ConPanqueque/Start/MainPool.lean). */
#include <sys/wait.h>
#include <sys/prctl.h>
#include <signal.h>
#include <errno.h>
struct pool_shared { volatile unsigned long next; volatile unsigned long abort; volatile unsigned long declined; };
static struct pool_shared *pool_sh;
static int pool_child = 0, pool_nkids = 0;
static pid_t *pool_kids;
static unsigned long pool_n = 0, pool_k = 0, pool_mine = 0;
static int pool_have = 0;

/* How many processes memory allows.  After the fork each process writes to memory the others then no longer
   share: its scratch tables and memos, and the persistent tables' slot arrays, whose inserts land on pages all
   over them.  Measured, that is 0.4-0.56 of the parent's own (non-file) memory at the fork, per process
   (std 0.55, cslib 0.56, mathlib about 0.4).  So with A that memory and M what the machine (or the control
   group, if it has a smaller limit) can still give, the pool takes the largest w <= PNK_JOBS with
   w * 0.6 * A <= M - reserve, and at least one.  PNK_NOMEMCAP=1 turns this off.  Fewer processes change
   nothing the proofs speak of: the claim counter covers every position for any number of them. */
static unsigned long status_kb(const char *file, const char *key) {
  FILE *f = fopen(file, "r"); if (!f) return 0;
  char line[256]; unsigned long v = 0; size_t kl = strlen(key);
  while (fgets(line, sizeof line, f)) if (!strncmp(line, key, kl)) { v = strtoul(line + kl, NULL, 10); break; }
  fclose(f); return v;
}
static unsigned long file_ul(const char *file) {
  FILE *f = fopen(file, "r"); if (!f) return ~0UL;
  char line[64]; unsigned long v = ~0UL;
  if (fgets(line, sizeof line, f) && line[0] >= '0' && line[0] <= '9') v = strtoul(line, NULL, 10);
  fclose(f); return v;
}
static long mem_jobs(long jobs) {
  if (jobs <= 1 || getenv("PNK_NOMEMCAP")) return jobs;
  unsigned long avail = status_kb("/proc/meminfo", "MemAvailable:"), total = status_kb("/proc/meminfo", "MemTotal:");
  unsigned long anon = status_kb("/proc/self/status", "RssAnon:");
  if (!avail || !total || !anon) return jobs;
  /* the process's control group and its ancestors (cgroup v2: one line "0::/path" in /proc/self/cgroup) */
  char cg[512] = "", path[640];
  FILE *f = fopen("/proc/self/cgroup", "r");
  if (f) {
    char line[600];
    while (fgets(line, sizeof line, f)) if (!strncmp(line, "0::", 3)) { snprintf(cg, sizeof cg, "%.500s", line + 3); break; }
    fclose(f);
    size_t l = strlen(cg); while (l && (cg[l - 1] == '\n' || cg[l - 1] == '/')) cg[--l] = 0;
  }
  for (;;) {
    snprintf(path, sizeof path, "/sys/fs/cgroup%s/memory.max", cg);
    unsigned long cmax = file_ul(path);
    snprintf(path, sizeof path, "/sys/fs/cgroup%s/memory.current", cg);
    unsigned long ccur = file_ul(path);
    if (cmax != ~0UL && ccur != ~0UL) {
      /* the group's own file pages can be dropped, so they are room too */
      snprintf(path, sizeof path, "/sys/fs/cgroup%s/memory.stat", cg);
      unsigned long filekb = status_kb(path, "file ") >> 10;
      unsigned long room = (cmax > ccur ? (cmax - ccur) >> 10 : 0) + filekb;
      if (room < avail) avail = room;
      if ((cmax >> 10) < total) total = cmax >> 10;
    }
    char *sl = strrchr(cg, '/');
    if (!sl) break;
    *sl = 0;
  }
  unsigned long reserve = total / 20 + (256UL << 10);
  unsigned long room = avail > reserve ? avail - reserve : 0;
  unsigned long each = anon / 10 * 6;
  long w = each ? (long)(room / each) : jobs;
  if (w < 1) w = 1;
  if (getenv("PNK_MEMLOG")) fprintf(stderr, "mem_jobs: avail %lu MB, own %lu MB, per process %lu MB: %ld of %ld\n",
                                    avail >> 10, anon >> 10, each >> 10, w < jobs ? w : jobs, jobs);
  return w < jobs ? w : jobs;
}

void ffispawn(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen;
  if (alen != 8 || pool_sh) exit(4);
  memcpy(&pool_n, a, 8);
  const char *e = getenv("PNK_JOBS");
  long jobs = e ? strtol(e, NULL, 10) : 1;
  if (jobs < 1) jobs = 1;
  if (jobs > 1024) jobs = 1024;
  jobs = mem_jobs(jobs);
  pool_sh = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
  if (pool_sh == MAP_FAILED) { perror("mmap shared"); exit(3); }
  pool_sh->next = 0; pool_sh->abort = 0; pool_sh->declined = 0;
  pool_kids = calloc((size_t)jobs, sizeof(pid_t));
  if (!pool_kids) exit(3);
  fflush(stdout); fflush(stderr);
  pid_t parent = getpid();
  for (long j = 1; j < jobs; j++) {
    pid_t p = fork();
    if (p < 0) { perror("fork"); break; }   /* fewer workers: the counter still covers every position */
    if (p == 0) {
      pool_child = 1;
      prctl(PR_SET_PDEATHSIG, SIGKILL);
      if (getppid() != parent) _exit(1);
      thp_arm();
      return;
    }
    pool_kids[pool_nkids++] = p;
  }
}

void fficlaim(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen;
  if (alen != 16) exit(4);
  unsigned long ans;
  if (!pool_sh) {
    ans = 1;                    /* no spawn: one process, every position its own */
  } else if (pool_sh->abort) {
    ans = 2;
  } else {
    if (!pool_have || pool_mine < pool_k) {
      pool_mine = __atomic_fetch_add(&pool_sh->next, 1, __ATOMIC_SEQ_CST);
      pool_have = 1;
    }
    ans = pool_mine == pool_k ? 1 : (pool_mine >= pool_n ? 2 : 0);
  }
  memcpy(a, &ans, 8);
  memcpy(a + 8, &pool_k, 8);
  pool_k++;
}

/* The parent's verdict on the children: wait for each; all exited 0.  pool_kids_declined: some child
   exited 2 (declined) and every other one exited 0 or 2 — the parent then declines instead of rejecting
   (a reject or a crash anywhere wins over a decline). */
static int pool_kids_declined = 0;
static int pool_children_ok(void) {
  int ok = 1, dec = 0, bad = 0;
  for (int j = 0; j < pool_nkids; j++) {
    int st;
    pid_t r;
    do r = waitpid(pool_kids[j], &st, 0); while (r < 0 && errno == EINTR);
    if (r != pool_kids[j] || !WIFEXITED(st) || WEXITSTATUS(st) != 0) {
      ok = 0;
      if (r == pool_kids[j] && WIFEXITED(st) && WEXITSTATUS(st) == 2) dec = 1; else bad = 1;
    }
  }
  pool_kids_declined = dec && !bad;
  return ok;
}
/* A failure anywhere stops the pool: the other processes are told to stop (claim answers 2), and the
   parent kills its children. */
static void pool_fail(void) {
  if (pool_sh) pool_sh->abort = 1;
  if (!pool_child) for (int j = 0; j < pool_nkids; j++) kill(pool_kids[j], SIGKILL);
}

/* The program's rejecting exit (`hang`): a record failed, or a resource ran out. */
void ffireject(unsigned char *c, long clen, unsigned char *a, long alen) {
  pool_fail();
  if (pool_child) _exit(1);
  (void)c; (void)clen; (void)a; (void)alen;
  printf("reject\n");
  fflush(stdout);
  exit(1);
}

/* The program's declining exit (`declineHang`): an axiom con-leche declines.  Never an acceptance.  In
   the pool, the declining process stops the others; its parent declines (see pool_children_ok). */
void ffidecline(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen; (void)a; (void)alen;
  if (pool_sh) pool_sh->declined = 1;
  pool_fail();
  if (pool_child) _exit(2);
  if (pool_sh) (void)pool_children_ok();   /* reap the children; a decline here stands either way */
  printf("declined\n");
  fflush(stdout);
  exit(2);
}

void cml_exit(int arg) {
  fflush(stdout);
  if (pool_child) { if (arg != 0) pool_fail(); _exit(arg == 0 ? 0 : 1); }
  if (arg == 0 && pool_children_ok()) { printf("accept\n"); fflush(stdout); exit(0); }
  if (arg == 0 && pool_kids_declined) { printf("declined\n"); fflush(stdout); exit(2); }
  if (arg == 0) { printf("reject\n"); fflush(stdout); exit(1); }
  pool_fail();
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
   16 MiB of descriptors, 76 table/memo bands of TW = 32 GiB, an 8 GiB environment heap, the persistent
   app table's 64 GiB band and a 256 GiB value heap: 2826256 MiB.  The default maps that plus 1 GiB of slack.  MAP_NORESERVE
   reserves no memory up front (only touched pages count), and fresh anonymous pages read zero,
   as the proofs' initial memory (`InitMem`) assumes. */
#define PNK_LAYOUT_MIB 2826256UL

int main(void) {
  const unsigned long mib = 1024UL * 1024UL;
  unsigned long mem = env_mib("PNK_MEM_SIZE", PNK_LAYOUT_MIB + 1024) * mib;
  unsigned long stack = env_mib("PNK_STACK_SIZE", 1024) * mib;
  char *m = mmap(PNK_BASE, mem + stack, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_FIXED_NOREPLACE, -1, 0);
  if (m == MAP_FAILED || m != PNK_BASE) { perror("mmap"); return 3; }
  thp_advise(m, m + mem, stack);
  cml_heap = m;
  cml_stack = m + mem;
  cml_stackend = m + mem + stack;
  cml_main();
  return 1; /* main returned without accepting */
}

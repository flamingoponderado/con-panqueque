/* C runtime of the nm-pancake M0 prototype (trusted, unverified).
   Maps the program's memory at fixed addresses, maps the input file at INB, and provides the FFI:
     @release(0,0,a,n)     hint: the n bytes at a read zero or are dead (see ffirelease)
     @huge(0,0,a,n)        hint: the n bytes at a are a densely used store (see ffihuge)
     @huge(d,64,0,0)       the same for the area of the hash table with descriptor d, which has just grown
     @stat(c,id,a,n)       print the n/8 words at a to stderr as "STAT id w0 w1 ..."
     @instr(0,0,a,8)       user-mode instructions executed so far (0 if the counter is unavailable)
     @verdict(0,0,a,40)    print the verdict and exit: a[4] = code, 0 accept (a[0] = records), else reject
     @early(0,0,a,16), @spawn(0,0,a,16)   may start worker processes (see the pool below)
     @claim(0,0,a,16)      whose is the next record position (see the pool below)
   (an id is the length of the first buffer, so that buffer must be mapped: GLOB, not 0)
   The front end adds its own (bignum, messages) in ffi_fe.c. */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/personality.h>
#include <errno.h>
#include <sys/stat.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#include <linux/perf_event.h>
#include <signal.h>
#include <sys/time.h>

#define GIB 0x40000000UL
#define GLOB (64 * GIB)
#define INB (GLOB + 1 * GIB)
#define IN_MAX 0x3FBFFF000UL   /* INLIM in src/50_fe_0defs.pk: the last 64 MiB of the region hold the program's own streams */
#define AUXT (INB + 0x3FC000000UL)
#define AUXLIM 0x2FFF000UL
#define MEM_LO (1 * GIB)
#define MEM_END_DEFAULT (GLOB + 248 * GIB)   /* GLOB + 200: 32 GiB record checkers (src/60_xo.pk); GLOB + 232: 16 GiB limb pool (src/03_big.pk) */

#ifdef PNK_C
void *cml_heap, *cml_stack, *cml_stackend;
#else
extern void *cml_heap, *cml_stack, *cml_stackend;
extern char cake_codebuffer_begin, cake_codebuffer_end;
extern char cake_bitmaps, cake_bitmaps_buffer_begin, cake_bitmaps_buffer_end;   /* (cake_bitmaps: nm_start.S) */
#endif
extern void cml_main(void);
void fe_exit_hook(void) __attribute__((weak));
#ifdef PNK_COUNT
extern uint64_t pnk_cnt[]; extern const char *pnk_names[]; extern int pnk_nfun;
#endif

static int perf_fd = -1;
static void perf_init(void) {
  struct perf_event_attr pe; memset(&pe, 0, sizeof pe);
  pe.type = PERF_TYPE_HARDWARE; pe.size = sizeof pe; pe.config = PERF_COUNT_HW_INSTRUCTIONS;
  pe.exclude_kernel = 1; pe.exclude_hv = 1;
  perf_fd = (int)syscall(SYS_perf_event_open, &pe, 0, -1, -1, 0);
}
void ffiinstr(unsigned char *c, long clen, unsigned char *a, long alen) {
  uint64_t v = 0; (void)c; (void)clen; (void)alen;
  if (perf_fd >= 0 && read(perf_fd, &v, 8) != 8) v = 0;   /* perf_fd < 0 unless NM_ISTAT is set */
  memcpy(a, &v, 8);
}
/* release: a hint.  The program calls it on a range it has just cleared itself (or whose content it will
   never read again before writing it).  NM_RELEASE=0: nothing.  Otherwise the whole pages inside the range are
   given back to the system; a private anonymous page then reads zero again.  For a range that the program
   cleared this changes nothing it can read; for the value store (rows are written whole before they are read)
   the content does not matter. */
static unsigned long z_calls, z_adv; static int z_on = -1;
void ffirelease(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen; z_calls++;
  if (z_on < 0) { const char *e = getenv("NM_RELEASE"); z_on = !(e && e[0] == '0'); }
  if (!z_on) return;
  /* small ranges are kept: the region tables fill them again at once, and a page costs a fault each time
     (Mathlib: 40 % fewer faults for 7 % more memory).  NM_RELMIN: the threshold in MiB, default 33 */
  static long relmin = -1; if (relmin < 0) { const char *e = getenv("NM_RELMIN"); relmin = (e ? atol(e) : 33) << 20; }
  if (alen < relmin) return;
  uintptr_t lo = (uintptr_t)a, hi = lo + (unsigned long)alen;
  uintptr_t plo = (lo + 4095) & ~4095UL, phi = hi & ~4095UL;
  if (plo < phi) { madvise((void *)plo, phi - plo, MADV_DONTNEED); z_adv += phi - plo; }
}
/* @huge(0,0,a,n): hint that the n bytes at a are a store the program fills densely and walks at
   random (the region stores and the four large region tables, nm_init): the runtime asks for
   transparent huge pages there, which removes most of the address-translation misses where the
   system grants them.  NM_THP=0: nothing.  No meaning for the program. */
/* One process and an input of 64 MiB or more: the runtime itself asks for transparent huge pages on every store
   of the program (all are filled densely from their start), but only while the system has free 2 MiB blocks
   (/proc/buddyinfo, read every THP_TICK ms by a timer whose handler runs on a stack of its own).  Without a free
   block the kernel would compact memory at each request, which costs more than the pages save.  Which pages back
   the memory changes nothing the program can read.  NM_THP=0: nothing of this. */
#define THP_TICK 20
#define THP_HI 64
#define THP_LO 32
static int thp_fd = -1, thp_state = -1, thp_managed; static unsigned long thp_ticks, thp_flips;
/* free 2 MiB blocks (order 9 and above) of the zones named Normal; of all zones where there is none.  The
   lower zones do not count otherwise: the kernel keeps their last blocks in reserve, so they stay free while
   a request already compacts. */
static long thp_free(void) {
  char b[8192]; ssize_t n = pread(thp_fd, b, sizeof b - 1, 0); if (n <= 0) return 0;
  long all = 0, norm = 0; int has = 0; b[n] = 0;
  for (char *l = b; *l; ) {           /* "Node 0, zone   Normal  c0 c1 .. c10": c_i blocks of 2^i pages */
    char *e = l; while (*e && *e != '\n') e++;
    char *p = l; while (p + 4 < e && memcmp(p, "zone", 4)) p++;
    if (p + 4 < e) {
      p += 4; while (p < e && *p == ' ') p++;
      int isn = e - p > 6 && !memcmp(p, "Normal", 6);
      while (p < e && *p != ' ') p++;
      long sum = 0;
      for (int f = 0; p < e; f++) {
        while (p < e && *p == ' ') p++;
        if (p >= e || *p < '0' || *p > '9') break;
        long v = 0; while (p < e && *p >= '0' && *p <= '9') v = v * 10 + (*p++ - '0');
        if (f >= 9) sum += v << (f - 9);
      }
      all += sum; if (isn) { norm += sum; has = 1; }
    }
    l = *e ? e + 1 : e;
  }
  return has ? norm : all;
}
static void thp_set(int on) {
  if (on == thp_state) return;
  thp_state = on; thp_flips++; int a = on ? MADV_HUGEPAGE : MADV_NOHUGEPAGE;
  madvise((void *)(1 * GIB), 63 * GIB, a);                        /* values, masks, frames, nodes */
  madvise((void *)(81 * GIB), GLOB + 200 * GIB - 81 * GIB, a);    /* levels, constants, front end, tables */
}
static void thp_tick(int s) {
  (void)s; int e = errno; long f = thp_free(); thp_ticks++;
  if (f >= THP_HI) thp_set(1); else if (f < THP_LO) thp_set(0);
  errno = e;
}
static void thp_start(unsigned long input) {
  const char *t = getenv("NM_THP"), *j = getenv("NM_JOBS");
  if (t && strcmp(t, "free")) return;
  if ((j && strcmp(j, "1")) || input < (64UL << 20)) return;
  if ((thp_fd = open("/proc/buddyinfo", O_RDONLY | O_CLOEXEC)) < 0) return;
  thp_managed = 1; thp_set(thp_free() >= THP_HI);
  static char sstk[65536]; stack_t ss; memset(&ss, 0, sizeof ss); ss.ss_sp = sstk; ss.ss_size = sizeof sstk;
  if (sigaltstack(&ss, 0)) return;          /* the handler never touches a stack of the program */
  struct sigaction sa; memset(&sa, 0, sizeof sa); sa.sa_handler = thp_tick; sa.sa_flags = SA_RESTART | SA_ONSTACK; sigaction(SIGALRM, &sa, 0);
  struct itimerval it = { { 0, THP_TICK * 1000 }, { 0, THP_TICK * 1000 } }; setitimer(ITIMER_REAL, &it, 0);
}
static int thp_on = -1;
/* the huge pages of [lo, hi) now, contents unchanged: a hash table is read before it is written, and a first read maps the
   shared page of zeros, which some kernels (6.12) replace by small pages at the first write */
static void thp_touch(uintptr_t lo, uintptr_t hi) { for (; lo < hi; lo += 2UL << 20) __atomic_fetch_or((unsigned char *)lo, 0, __ATOMIC_RELAXED); }
static unsigned long in_size;   /* the input's bytes */
#ifndef MADV_COLLAPSE
#define MADV_COLLAPSE 25
#endif
void ffihuge(unsigned char *c, long clen, unsigned char *a, long alen) {
  /* a table that has grown: its area is named by its descriptor (words 0 and 2); 2 MiB at least */
  if (clen == 64) { uint64_t *d = (uint64_t *)c; a = (unsigned char *)d[0]; alen = (long)((d[2] - d[0]) | 0x200000UL); }
  if (thp_on < 0) { const char *e = getenv("NM_THP"); thp_on = !(e && e[0] == '0' && !e[1]); }
  if (!thp_on || thp_managed) return;
  /* (a store is named with its whole room before it is used, a hash table with its size when it has grown to 1 MiB) */
  /* asked for whether or not the system has free 2 MiB blocks at the moment, so that a run does not depend on it */
  uintptr_t lo = ((uintptr_t)a + 0x1FFFFFUL) & ~0x1FFFFFUL, hi = ((uintptr_t)a + (unsigned long)alen) & ~0x1FFFFFUL;
  /* a huge page costs as much as about 50 small ones: for an input below 4 MiB the first 2 MiB of a store stay as
     main (first2) has them */
  if ((unsigned long)alen >= (64UL << 20) && in_size < (4UL << 20)) lo += 2UL << 20;
  if (lo >= hi) return;
  madvise((void *)lo, hi - lo, MADV_HUGEPAGE);
  /* a table that has grown is filled at once, and an earlier, smaller size of it had its place at the start of the
     same area: where small pages are mapped already the kernel gives no huge page by itself, but it exchanges them
     on request.  The contents stay as they are; a kernel before 6.1 refuses, which changes nothing */
  if ((unsigned long)alen < (64UL << 20)) { thp_touch(lo, hi); int e = errno; madvise((void *)lo, hi - lo, MADV_COLLAPSE); errno = e; }
}
/* NM_ACCT=1 (measurement only): the region stores and tables at the region reset with the largest sum,
   and the permanent stores at exit.  Called from region_reset through @stat id 200. */
static struct { const char *n; unsigned long d; int sh; int region; } acct_t[] = {
  {"T_VT", 0x1180, 2, 1}, {"T_FT", 0x11C0, 2, 1}, {"T_EV", 0x1200, 2, 1}, {"T_TYT", 0x1240, 4, 1}, {"T_TYI", 0x1C00, 4, 1},
  {"T_POS", 0x1280, 4, 1}, {"T_NEG", 0x12C0, 4, 1}, {"T_GUARD", 0x1300, 4, 1}, {"T_CHKM", 0x1340, 4, 1}, {"T_PX", 0x1380, 4, 1},
  {"T_TYO", 0x13C0, 4, 1}, {"T_FAR", 0x1400, 4, 1}, {"T_SUB", 0x1440, 4, 1}, {"T_LINST", 0x10C0, 4, 1}, {"T_LSINST", 0x1100, 4, 1},
  {"T_LV", 0x1000, 4, 0}, {"T_LL", 0x1040, 3, 0}, {"T_INST", 0x1080, 4, 0}, {"T_LVEQ", 0x1140, 4, 0}, {"T_LVNF", 0x1480, 4, 0},
  {"T_BIG", 0x14C0, 3, 0}, {"T_FE_NAME", 0x1800, 3, 0}, {"T_FE_PS", 0x1840, 3, 0}, {"T_FE_BLOB", 0x1880, 3, 0}, {"T_XFB", 0x1500, 4, 0} };
#define ACCT_NT (sizeof acct_t / sizeof *acct_t)
static char acct_best[8192]; static unsigned long acct_max; static int acct_on = -1;
static unsigned long cell(unsigned long off) { return *(uint64_t *)(GLOB + off); }
static unsigned long acct_tabs(char *o, size_t cap, int region) {
  unsigned long tot = 0; size_t k = 0;
  for (unsigned i = 0; i < ACCT_NT; i++) if (acct_t[i].region == region) {
    uint64_t *d = (uint64_t *)(GLOB + acct_t[i].d); if (!d[0]) continue;
    unsigned long slots = (d[2] - d[0]) >> acct_t[i].sh, by = d[2] - d[0]; tot += by;
    if (o && k < cap) k += snprintf(o + k, cap - k, "ACCT   %-10s %9.1f MiB  slots %10lu  entries %10lu  load %.2f\n", acct_t[i].n, by / 1048576.0, slots, (unsigned long)d[3], slots ? (double)d[3] / slots : 0.0);
  }
  return tot;
}
static void acct_region(void) {
  if (cell(0x410) == 0) return;   /* the reset inside nm_init */
  unsigned long vn = cell(0x408) - 0x08000000UL, sp = cell(0x410) - 0x10000000UL, fw = cell(0x418) - 0x80000000UL, fc = cell(0x420);
  unsigned long tot = vn * 52 + sp * 4 + fw * 8 + fc * 32 + acct_tabs(0, 0, 1);
  if (tot <= acct_max) return;
  acct_max = tot;
  int k = snprintf(acct_best, sizeof acct_best, "ACCT region at its largest reset: %.1f MiB (record %lu)\nACCT   values     %9.1f MiB  %lu rows of 32 + 16 + 4 B\nACCT   spines     %9.1f MiB  %lu entries\nACCT   frames     %9.1f MiB  %lu words\nACCT   far cells  %9.1f MiB  %lu\n",
    tot / 1048576.0, cell(0x460), vn * 52 / 1048576.0, vn, sp * 4 / 1048576.0, sp, fw * 8 / 1048576.0, fw, fc * 32 / 1048576.0, fc);
  acct_tabs(acct_best + k, sizeof acct_best - k, 1);
}
static void acct_exit(void) {
  static char b[4096];
  fputs(acct_best, stderr);
  unsigned long nn = cell(8) - 0x80000000UL, names = cell(48), lv = cell(16);
  fprintf(stderr, "ACCT permanent stores at exit\nACCT   node rows  %9.1f MiB  %lu nodes of 16 B\nACCT   names      %lu ids   levels %lu   bignums %lu, limbs %.1f MiB\n",
    nn * 16 / 1048576.0, nn, names, lv, cell(0x510), cell(0x518) * 4 / 1048576.0);
  acct_tabs(b, sizeof b, 0); fputs(b, stderr);
  fprintf(stderr, "ACCT flushes %lu, records %lu\n", cell(0x468), cell(0x460));
}
/* the statistics on stderr, on request (each line is a system call or more) */
static int stat_on(void) { static int on = -1; if (on < 0) on = getenv("NM_ISTAT") != NULL || getenv("NM_STAT") != NULL; return on; }
void fe_pos_write(void);
void ffistat(unsigned char *c, long id, unsigned char *a, long alen) {
  (void)c;
  if (id == 200) { if (acct_on < 0) acct_on = getenv("NM_ACCT") != NULL; if (acct_on) acct_region(); return; }
  if (!stat_on()) return;
  fprintf(stderr, "STAT %ld", id);
  for (long i = 0; i + 8 <= alen; i += 8) { uint64_t v; memcpy(&v, a + i, 8); fprintf(stderr, " %lu", v); }
  fprintf(stderr, "\n");
}
static void finish(void) {
  if (fe_exit_hook && stat_on()) fe_exit_hook();
#ifdef PNK_COUNT
  for (int i = 0; i < pnk_nfun; i++) if (pnk_cnt[i]) fprintf(stderr, "CALLS %s %lu\n", pnk_names[i], pnk_cnt[i]);
#endif
  fe_pos_write();
  if (getenv("NM_ACCT")) { acct_region(); acct_exit(); }
  if (getenv("NM_MEMMAP")) {   /* resident MiB per GiB of the address range, at exit */
    static unsigned char vec[GIB / 4096];
    for (unsigned long g = 1; g < 312; g++) {
      if (mincore((void *)(g * GIB), GIB, vec) != 0) continue;
      unsigned long n = 0; for (unsigned long i = 0; i < GIB / 4096; i++) n += vec[i] & 1;
      if (n >= 256) fprintf(stderr, "MEMMAP GiB %3lu: %5lu MiB\n", g, n / 256);
    }
  }
  if (!stat_on()) return;
  fprintf(stderr, "MEM release hints: %lu calls, %lu bytes given back\n", z_calls, z_adv);
  FILE *f = fopen("/proc/self/status", "r"); char l[256];
  if (f) { while (fgets(l, sizeof l, f)) if (!strncmp(l, "VmHWM", 5)) fprintf(stderr, "MEM %s", l); fclose(f); }
}
/* ---- The worker pool (NM_JOBS processes at a time, default 1: no fork).  What is assumed of
   these calls: docs/SOUNDNESS.md, N3 and N4.
   early: called while the input is read, a[0] = bytes, a[1] = records read so far.  a[0] = 1: this process stops reading
          and works on them (it was just forked); 0: read on.
   agree: a[0] = b, a[1] = the record at position b of this process's fold order, for each built-in slot b, before spawn.
          The words are left as they are.  An early worker whose records differ from the first process's is ended.
   spawn: a[0] = m, the number of positions of this process's fold order, a[1] = 1 (+ 2 in an early worker) if the
          order is, behind the built-in slots, that of the input.  The words are left as they are.  An early worker
          with a[1] = 2 is ended.  In the first process: if a[1] = 0, or an early worker's records in the built-in
          slots are others, the early workers are killed and every position is handed out again.
   claim: called once per position, in increasing order; the k-th call of a process is for position k,
          and it passes a[0] = k, a[1] = m (anything else ends the process).  The answer: a[1] = k; a[0] = 1: this process checks position k; 0: another process does; 2: stop: every
          position from k on that this process knows is another's, or some process failed.
   Workers are forked by the first process, in any of the three calls, while fewer than NM_JOBS run and
   enough positions are left.  Positions are handed out in increasing order, a block of neighbours at a time: large
   blocks first, then smaller ones (a 4 x NM_JOBS-th of what is left, at least NM_BLOCK)
   (neighbouring records share values in a process's region), from one counter in a shared page, to a
   process only below its own m; so when the first process is told to stop, every position below its m has
   been answered 1 by exactly one process, unless the pool stops early.
   The verdict: the first process accepts only if its own run accepted, every worker ended with status 0 (or
   9: it claimed nothing) and no process noted a failure.  After a failure at position f nothing more is
   handed out, but positions below f are finished, so the failure reported is the first one in the fold
   order, as with one process.  If the first process fails while reading, that is the verdict. */
#include <sys/wait.h>
#include <sys/prctl.h>
#include <signal.h>
#include <time.h>
#include <sys/resource.h>
#define POOL_MAX 1024
struct pool_fail { volatile unsigned long set, pos, code, rec, line; };
#define SLOTS 16
struct pool_shared { volatile unsigned long next, failed; struct pool_fail f[POOL_MAX]; volatile unsigned long slot[POOL_MAX][SLOTS]; };   /* slot: 1 + the record */
static struct pool_shared *pool_sh;
static pid_t pool_kid[POOL_MAX];               /* 0: ended */
static int pool_me, pool_ids = 1, pool_live, pool_bad, pool_noearly, pool_spawned, pool_early;
static long pool_jobs = -1;
static unsigned long pool_own, pool_n, pool_k, pool_lo, pool_hi, pool_block = 64, pool_guide = 4, pool_div = 1, pool_min = 60;
/* NM_POOLSTAT=1 (measurement only): wall and CPU seconds of each process at some points */
static void pool_stat(const char *w) {
  static int on = -1; static double t0; if (on < 0) on = getenv("NM_POOLSTAT") != NULL;
  if (!on) return;
  struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); double d = t.tv_sec + t.tv_nsec * 1e-9; if (t0 == 0) t0 = d;
  struct rusage r; getrusage(RUSAGE_SELF, &r);
  fprintf(stderr, "POOL %d %-6s wall %.2f user %.2f sys %.2f minflt %ld own %lu of %lu\n", pool_me, w, d - t0, r.ru_utime.tv_sec + r.ru_utime.tv_usec * 1e-6,
          r.ru_stime.tv_sec + r.ru_stime.tv_usec * 1e-6, r.ru_minflt, pool_own, pool_n);
}
static int pool_on(void) {
  if (pool_jobs < 0) {
    const char *e = getenv("NM_JOBS"); pool_jobs = e ? strtol(e, NULL, 10) : 1;
    if (pool_jobs < 1) pool_jobs = 1;
    if (pool_jobs > POOL_MAX / 4) pool_jobs = POOL_MAX / 4;
    /* a process costs about a millisecond (its page tables, the stores it writes again): one for each MiB of input */
    if (!getenv("NM_ALLJOBS")) { long most = *(uint64_t *)GLOB >> 20; if (most < 1) most = 1; if (pool_jobs > most) pool_jobs = most; }
    if ((e = getenv("NM_BLOCK")) && strtol(e, NULL, 10) > 0) pool_block = strtoul(e, NULL, 10);
    if ((e = getenv("NM_GUIDE"))) pool_guide = strtoul(e, NULL, 10);
    if ((e = getenv("NM_DIV"))) pool_div = strtoul(e, NULL, 10);
    if ((e = getenv("NM_MIN"))) pool_min = strtoul(e, NULL, 10);
    pool_noearly = getenv("NM_NOEARLY") != NULL;
    if (pool_jobs > 1) {
      pool_sh = mmap(NULL, sizeof *pool_sh, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
      if (pool_sh == MAP_FAILED) { perror("mmap pool"); exit(3); }
      pool_sh->failed = ~0UL;
    }
  }
  return pool_jobs > 1;
}
static void pool_ended(int j, int st) {
  int code = WIFEXITED(st) ? WEXITSTATUS(st) : -1;
  pool_kid[j] = 0; pool_live--;
  if (code == 9) pool_noearly = 1; else if (code != 0) pool_bad = 1;
}
static void pool_reap(int wait) {
  for (int j = 1; j < pool_ids; j++) if (pool_kid[j]) {
    int st; pid_t r;
    do r = waitpid(pool_kid[j], &st, wait ? 0 : WNOHANG); while (r < 0 && errno == EINTR);
    if (r == pool_kid[j]) pool_ended(j, st); else if (r < 0) pool_ended(j, 0x100);
  }
}
static void pool_kill(void) {
  for (int j = 1; j < pool_ids; j++) if (pool_kid[j]) kill(pool_kid[j], SIGKILL);
  pool_reap(1);
}
/* fork one worker: 1 in the worker */
static int pool_fork(void) {
  if (pool_ids >= POOL_MAX) return 0;
  fflush(stdout); fflush(stderr);
  pid_t parent = getpid(), p = fork();
  if (p < 0) { pool_jobs = pool_live + 1; return 0; }   /* fewer workers: the counter still covers every position */
  if (p == 0) {
    pool_me = pool_ids; pool_live = 0; pool_lo = pool_hi = 0; pool_own = 0;
    prctl(PR_SET_PDEATHSIG, SIGKILL); if (getppid() != parent) _exit(3);
    return 1;
  }
  pool_kid[pool_ids++] = p; pool_live++;
  return 0;
}
void ffiearly(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen;
  if (alen != 16) return;
  uint64_t v[2]; memcpy(v, a, 16);
  unsigned long total = v[0] ? (unsigned long)((double)v[1] * (double)*(uint64_t *)GLOB / (double)v[0]) : 0;   /* about so many records in all */
  v[0] = 0; memcpy(a, v, 16);
  if (!pool_on()) return;
  pool_reap(0);
  unsigned long next = pool_sh->next, need = v[1] / pool_div > total / 100 * pool_min ? v[1] / pool_div : total / 100 * pool_min;
  while (!pool_noearly && pool_sh->failed == ~0UL && pool_live < pool_jobs - 1 && v[1] >= next + need) {
    if (pool_live == 0) pool_stat("early");
    if (pool_fork()) { v[0] = 1; memcpy(a, v, 16); pool_early = 1; return; }
  }
}
/* do the records of worker j in the built-in slots differ from the first process's, as far as both are known? */
static int pool_differ(int j) {
  for (int b = 0; b < SLOTS; b++) {
    unsigned long x = __atomic_load_n(&pool_sh->slot[0][b], __ATOMIC_SEQ_CST), y = __atomic_load_n(&pool_sh->slot[j][b], __ATOMIC_SEQ_CST);
    if (x && y && x != y) return 1;
  }
  return 0;
}
void ffiagree(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen;
  uint64_t v[2]; if (alen != 16) exit(3);
  memcpy(v, a, 16);
  if (v[0] >= SLOTS) exit(3);
  if (!pool_on()) return;
  __atomic_store_n(&pool_sh->slot[pool_me][v[0]], v[1] + 1, __ATOMIC_SEQ_CST);
}
static int pool_top_up(void) {   /* 1 in a new worker */
  pool_reap(0);
  while (pool_live < pool_jobs - 1 && pool_sh->failed == ~0UL && pool_sh->next + 2 * pool_block < pool_n) if (pool_fork()) return 1;
  return 0;
}
void ffispawn(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen;
  if (alen != 16 || pool_spawned) exit(3);
  pool_spawned = 1;
  uint64_t v[2]; memcpy(v, a, 16); pool_n = v[0];
  if (!pool_early && v[1] > 1) exit(3);   /* only a process that was told to may stop reading */
  if (!pool_on()) return;
  if (pool_early) { if (v[1] != 3 || pool_differ(pool_me)) _exit(9); return; }
  pool_stat("spawn");
  int bad = !v[1]; for (int j = 1; j < pool_ids; j++) bad |= pool_differ(j);
  if (bad && pool_ids > 1) {
    pool_kill(); pool_bad = 0; pool_sh->next = 0; pool_sh->failed = ~0UL; memset((void *)pool_sh->f, 0, sizeof pool_sh->f);
  }
  pool_top_up();
}
void fficlaim(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen;
  if (alen != 16) exit(3);
  uint64_t v[2]; memcpy(v, a, 16);
  unsigned long k = pool_k++, ans = 1;
  if (v[0] != k || v[1] != pool_n) exit(3);
  if (pool_on()) {
    if (k >= pool_hi) {
      if (!pool_me) pool_top_up();
      pool_lo = __atomic_load_n(&pool_sh->next, __ATOMIC_SEQ_CST);
      do {
        unsigned long b = pool_guide && pool_lo < pool_n ? (pool_n - pool_lo) / (pool_jobs * pool_guide) : 0;
        if (b < pool_block) b = pool_block;
        pool_hi = pool_lo + b < pool_n ? pool_lo + b : pool_n;
      }
      while (pool_lo < pool_n && pool_sh->failed == ~0UL && !__atomic_compare_exchange_n(&pool_sh->next, &pool_lo, pool_hi, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST));
      if (pool_lo >= pool_n || pool_sh->failed != ~0UL) { pool_lo = pool_n; pool_hi = 0; }
    }
    if (pool_lo >= pool_n || k > pool_sh->failed) ans = 2;
    else ans = k >= pool_lo;
    pool_own += ans == 1;
  }
  { static int walk = -1; if (walk < 0) { walk = getenv("NM_WALK") != NULL; pool_stat("walk"); } if (walk) ans = 0; }   /* measurement only: claim nothing (never accepts) */
  memcpy(a, &ans, 8); memcpy(a + 8, &k, 8);
}
/* An input the readers refuse (code 15) may be JSON in another spelling than lean4export's: the program is
   run once more, from the start, with G_RESPELL set (src/51_fe_canon.pk re-spells the whole input first). */
#define G_RESPELL (GLOB + 0x4C8)
static char **main_argv;
/* Is there no hope that another spelling helps line k (counted from 1)?  Only what is certain: the line is not
   UTF-8, it has half a surrogate pair as an escape, or it is a byte array that is not a string of pairs of
   lower-case hexadecimal digits.  A wrong yes would refuse a file, never accept one. */
static int hex4(const unsigned char *p, const unsigned char *e) {
  int x = 0;
  if (e - p < 4) return -1;
  for (int i = 0; i < 4; i++) { int c = p[i], d = c >= '0' && c <= '9' ? c - '0' : (c | 32) >= 'a' && (c | 32) <= 'f' ? (c | 32) - 'a' + 10 : -1; if (d < 0) return -1; x = x * 16 + d; }
  return x;
}
/* the byte array whose line starts at p */
static int bad_bytes(const unsigned char *p, const unsigned char *e) {
  static const char ba[] = "{\"byteArrayVal\":";
  if ((size_t)(e - p) > sizeof ba && !memcmp(p, ba, sizeof ba - 1)) {
    const unsigned char *q = p + sizeof ba - 1;
    if (*q == '[' || *q == '{') return 1;
    if (*q == '"') {
      unsigned long n = 0; q++;
      while (q < e && ((*q >= '0' && *q <= '9') || (*q >= 'a' && *q <= 'f'))) { q++; n++; }
      if (q < e && *q != '\\' && (*q != '"' || n % 2)) return 1;
    }
  }
  return 0;
}
/* the text from p to e: not UTF-8, or half a surrogate pair */
static int bad_text(const unsigned char *p, const unsigned char *e) {
  while (e - p >= 8) {   /* plain text, eight bytes at a time */
    uint64_t w; memcpy(&w, p, 8);
    uint64_t y = w ^ 0x5C5C5C5C5C5C5C5CUL;
    if ((w | ((y - 0x0101010101010101UL) & ~y)) & 0x8080808080808080UL) break;
    p += 8;
  }
  while (p < e) {
    if (e - p >= 8) {
      uint64_t w; memcpy(&w, p, 8);
      uint64_t y = w ^ 0x5C5C5C5C5C5C5C5CUL;
      if (!((w | ((y - 0x0101010101010101UL) & ~y)) & 0x8080808080808080UL)) { p += 8; continue; }
    }
    unsigned c = *p;
    if (c == '\\') {
      if (e - p < 2) return 0;
      if (p[1] != 'u') { p += 2; continue; }
      int x = hex4(p + 2, e);
      if (x < 0) return 0;
      p += 6;
      if (x >= 0xDC00 && x < 0xE000) return 1;
      if (x >= 0xD800 && x < 0xDC00) {
        if (e - p < 6 || p[0] != '\\' || p[1] != 'u') return 1;
        int y = hex4(p + 2, e);
        if (y < 0xDC00 || y >= 0xE000) return 1;
        p += 6;
      }
      continue;
    }
    if (c < 0x80) { p++; continue; }
    int n = c >= 0xC2 && c < 0xE0 ? 1 : c >= 0xE0 && c < 0xF0 ? 2 : c >= 0xF0 && c < 0xF5 ? 3 : 0;
    if (!n || e - p <= n) return 1;
    for (int i = 1; i <= n; i++) if ((p[i] & 0xC0) != 0x80) return 1;
    if ((c == 0xE0 && p[1] < 0xA0) || (c == 0xED && p[1] >= 0xA0) || (c == 0xF0 && p[1] < 0x90) || (c == 0xF4 && p[1] >= 0x90)) return 1;
    p += n + 1;
  }
  return 0;
}
static int hopeless(unsigned long k) {
  const unsigned char *p = (const unsigned char *)INB, *end = p + in_size, *e;
  if (!k) return 0;
  while (--k) { p = memchr(p, '\n', (size_t)(end - p)); if (!p) return 0; p++; }
  e = memchr(p, '\n', (size_t)(end - p)); if (!e) e = end;
  return bad_bytes(p, e) || bad_text(p, e);
}
/* the same for a whole small input, before the program is started */
static int hopeless_input(void) {
  const unsigned char *b = (const unsigned char *)INB, *end = b + in_size, *p = b;
  if (in_size > (1UL << 20)) return 0;
  if (bad_text(b, end)) return 1;
  static const char t[] = "\n{\"byteArrayVal\":";
  while ((p = memmem(p, (size_t)(end - p), t, sizeof t - 1))) {
    const unsigned char *e = memchr(p + 1, '\n', (size_t)(end - p - 1)); if (!e) e = end;
    if (bad_bytes(p + 1, e)) return 1;
    p++;
  }
  return 0;
}
/* is the start of a small input not spelled as lean4export does (sorted keys)?  Then the text is re-spelled in the
   first run already; a wrong answer costs time only */
#ifndef RESPELL_ALL
#define RESPELL_ALL 16384
#endif
static int other_spelling(void) {
  static const char *const w[] = {"{\"inductive\":{\"types\"", "{\"def\":{\"name\"", "{\"thm\":{\"name\"", "{\"axiom\":{\"name\"", "{\"opaque\":{\"name\""};
  unsigned long n = in_size < 16384 ? in_size : 16384;
  if (in_size && ((const char *)INB)[in_size - 1] != '\n') return 1;   /* the last line has no end */
  if (in_size > (1UL << 20)) return 0;
  if (in_size < RESPELL_ALL) return 1;   /* so short that re-spelling costs less than a second run would */
  for (size_t i = 0; i < sizeof w / sizeof *w; i++) if (memmem((void *)INB, n, w[i], strlen(w[i]))) return 1;
  const char *p = (const char *)INB, *end = p + n;
  while ((p = memmem(p, (size_t)(end - p), "{\"ie\":", 6))) {
    p += 6; while (p < end && *p >= '0' && *p <= '9') p++;
    if (end - p > 4 && p[0] == ',' && p[1] == '"' && (p[2] == 'a' || p[2] == 'b' || p[2] == 'c' || p[2] == 'f')) return 1;
  }
  return 0;
}
static void respell(const uint64_t *v) {
  if (v[4] != 15 || getenv("NM_RESPELL") || hopeless(v[3])) return;
  setenv("NM_RESPELL", "1", 1);
  execv("/proc/self/exe", main_argv);
  unsetenv("NM_RESPELL");
}
/* The pins' text is only used to accept a definition of one of the pinned operations, and the program declines
   (code 17) when no pin set fits it.  A small input that does not seem to define one is therefore run with
   PIN_STUB, one empty pin set, and if it is declined it is run once more, from the start, with the pin file. */
static int pin_part;   /* 1: the program was given PIN_STUB, 2: a part of the pin file (PIN_PARTS), 3: PIN_LIGHT, 0: the whole file */
#define G_PN_WANT 300648006136UL   /* the program met a set that fits but has no proofs (src/74_pin4_gate.pk) */
static int pin_has;    /* the operations of pin_w whose pins the program was given */
static const char *const pin_w[] = {"div", "mod", "gcd", "land", "lor", "xor", "shiftLeft", "shiftRight", "utf8EncodeChar"};
/* could the text have the name of a pinned operation whose pins were not given, in any spelling? */
static int pin_named(void) {
  if (memmem((void *)INB, in_size, "\\u", 2)) return 1;
  for (size_t i = 0; i < sizeof pin_w / sizeof *pin_w; i++) if (!(pin_has >> i & 1)) {
    char t[64]; int k = snprintf(t, sizeof t, "\"%s\"", pin_w[i]);
    if (memmem((void *)INB, in_size, t, (size_t)k)) return 1;
  }
  return 0;
}
static void repin(const uint64_t *v) {
  if (v[4] != 17 || !pin_part) return;
  if (pin_part == 3) { if (!*(volatile uint64_t *)G_PN_WANT) return; }   /* no set would have fit with its proofs either */
  else if (!pin_named()) return;
  setenv("NM_FULLPINS", "1", 1);
  execv("/proc/self/exe", main_argv);
}
/* Does the line where the reader stopped define an index that is too big for the program's tables?  Then the text may
   be a good one, and the verdict is "declined".  (An undefined index that is only used is an error of the text.)
   The key of the defined index is the first or the last one of a line: other orders are re-spelled before this. */
#define NAME_LIM 240000000UL    /* fe_newix in fe/2lines.pkt */
#define LEVEL_LIM 134217728UL   /* the same */
#define EXPR_LIM 1000000000UL   /* at most nine digits are read */
#define G_NNM (GLOB + 0x1908)   /* FE_NNM: 1 + the largest name index */
static int big_number(const unsigned char *p, const unsigned char *e, unsigned long lim) {
  unsigned long x = 0;
  if (p == e || *p == '0') return 0;
  for (; p < e; p++) {
    if (*p < '0' || *p > '9') return 0;
    if (x < lim) x = 10 * x + (*p - '0');
  }
  return x >= lim;
}
extern unsigned long rel_end, rel_lines;   /* ffi_fe.c */
static int big_index(unsigned long k) {
  if (!*(volatile uint64_t *)G_NNM) return 0;   /* the reader has not started: the re-spelling refused the text, and left it half rewritten */
  unsigned long n = *(volatile uint64_t *)GLOB;   /* the length of the text, which may have been re-spelled */
  if (n > in_size + 1) n = in_size;
  const unsigned char *p = (const unsigned char *)INB, *end = p + n, *e, *d;
  if (rel_end) {   /* of a re-spelled text, what was given back holds the file's bytes again */
    if (k <= rel_lines) return 0;
    k -= rel_lines; p = (const unsigned char *)rel_end;
  }
  if (!k || p >= end) return 0;
  while (--k) { p = memchr(p, '\n', (size_t)(end - p)); if (!p) return 0; p++; }
  e = memchr(p, '\n', (size_t)(end - p)); if (!e) e = end;
  if (e - p < 8 || e[-1] != '}') return 0;
  unsigned long lim = !memcmp(p, "{\"in\":", 6) ? NAME_LIM : !memcmp(p, "{\"il\":", 6) ? LEVEL_LIM : !memcmp(p, "{\"ie\":", 6) ? EXPR_LIM : 0;
  if (lim) { p += 6; d = memchr(p, ',', (size_t)(e - p)); return d && big_number(p, d, lim); }
  for (d = --e; d > p && d[-1] >= '0' && d[-1] <= '9'; d--) ;
  return d - p >= 6 && !memcmp(d - 6, ",\"ie\":", 6) && big_number(d, e, EXPR_LIM);
}
static int say(const uint64_t *v) {
  long code = (long)v[4]; int r = 1;
  if (code == 0) { printf("nm-pancake: accepted %lu declarations (%lu checked, %lu trusted)\n", v[0], v[1], v[2]); r = 0; }
  else if (code == 17) { printf("nm-pancake: declined: outside the supported fragment, at record %lu (line %lu)\n", v[0], v[3]); r = 2; }
  else if ((code == 15 || code == 11) && ((code == 11 && *(volatile uint64_t *)G_NNM == NAME_LIM) || big_index(v[3]))) {   /* (the largest name index is refused at the end of the text) */
    printf("nm-pancake: declined: an index too big for the program's tables, at record %lu (line %lu)\n", v[0], v[3]); r = 2; }
  else if (code == 1 || code == 11 || code == 21) { printf("nm-pancake: abnormal stop: code %ld (1 internal, 11 capacity, 21 memo cell) at record %lu (line %lu)\n", code, v[0], v[3]); r = 3; }
  else printf("nm-pancake: rejected: code %ld at record %lu (line %lu)\n", code, v[0], v[3]);
  fflush(stdout); return r;
}
void ffiverdict(unsigned char *c, long clen, unsigned char *a, long alen) {
  /* the code is the fifth word of the block: a config length with no buffer behind it would be a
     read outside the program's memory in Pancake's semantics */
  uint64_t v[5] = {0, 0, 0, 0, 1}; (void)c; (void)clen;
  if (alen == 40) memcpy(v, a, 40);
  if (getenv("NM_WALK")) { pool_stat("end"); finish(); exit(3); }
  if (!pool_sh) { respell(v); repin(v); finish(); exit(say(v)); }
  if (!pool_me && !pool_spawned) { pool_kill(); respell(v); repin(v); finish(); exit(say(v)); }   /* the input was not read to its end */
  if (v[4] != 0) {   /* note the failure; the position is the one last claimed */
    struct pool_fail *f = &pool_sh->f[pool_me]; unsigned long pos = pool_k ? pool_k - 1 : 0, old = pool_sh->failed;
    f->pos = pos; f->code = v[4]; f->rec = v[0]; f->line = v[3]; __atomic_store_n(&f->set, 1, __ATOMIC_SEQ_CST);
    while (pos < old && !__atomic_compare_exchange_n(&pool_sh->failed, &old, pos, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) ;
  }
  pool_stat("end");
  if (pool_me) _exit(v[4] != 0 ? 1 : pool_spawned ? 0 : 9);
  pool_reap(1);
  struct pool_fail *first = NULL;
  for (int j = 0; j < POOL_MAX; j++) { struct pool_fail *f = &pool_sh->f[j]; if (f->set && (!first || f->pos < first->pos)) first = f; }
  if (first) { uint64_t w[5] = {0, 0, 0, 0, first->code}; if (!pool_bad) repin(w); }
  finish();
  if (first) { v[0] = first->rec; v[3] = first->line; v[4] = first->code; exit(say(v)); }
  if (pool_bad) { printf("nm-pancake: abnormal stop: a worker process ended without a verdict\n"); fflush(stdout); exit(3); }
  if (pool_sh->next < pool_n) { printf("nm-pancake: abnormal stop: positions left\n"); fflush(stdout); exit(3); }
  exit(say(v));
}
void cml_exit(int arg) {
  fflush(stdout);
  if (arg != 0) fprintf(stderr, "nm-pancake: abnormal exit %d (2 = stack overflow)\n", arg);
  if (pool_me) _exit(3);
  exit(arg == 0 ? 4 : 3);   /* main never returns normally: it ends in @verdict */
}
void cml_err(int arg) { cml_exit(arg); }
#ifndef PNK_C
void cml_clear(void) { __builtin___clear_cache(&cake_codebuffer_begin, &cake_codebuffer_end); }
#endif

/* The Nat operations' pins (src/74_pin3_aux.pk pin_load): a lean4export stream the checker reads at
   start-up with its own ingest.  It is mapped (privately) at AUXT and its length is written to the
   cell GLOB + 0x800.  The path: the environment variable, else pins/<name> under the
   working directory, else under the directory two levels above the executable (W/build/full/nmc ->
   W/pins), else NM_PINS_DIR if compiled in.  A file that cannot be read is an error exit (3). */
static void map_aux(const char *env, const char *name) {
  char path[4096]; const char *p = getenv(env); int fd = -1;
  if (p) fd = open(p, O_RDONLY);
  else {
    snprintf(path, sizeof path, "pins/%s", name); p = path; fd = open(path, O_RDONLY);
    if (fd < 0) {
      char exe[2048]; ssize_t n = readlink("/proc/self/exe", exe, sizeof exe - 1);
      if (n > 0) {
        exe[n] = 0;
        for (int up = 0; up < 3; up++) { char *sl = strrchr(exe, '/'); if (sl) *sl = 0; }
        snprintf(path, sizeof path, "%s/pins/%s", exe, name); fd = open(path, O_RDONLY);
      }
    }
#ifdef NM_PINS_DIR
    if (fd < 0) { snprintf(path, sizeof path, "%s/%s", NM_PINS_DIR, name); fd = open(path, O_RDONLY); }
#endif
  }
  struct stat st;
  if (fd < 0 || fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size == 0 || (unsigned long)st.st_size + 4096 > AUXLIM) {
    fprintf(stderr, "nm-pancake: cannot read the pin file %s (set %s to its path)\n", p, env); exit(3);
  }
  if (mmap((void *)AUXT, (size_t)st.st_size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_FIXED, fd, 0) != (void *)AUXT) { perror("mmap pins"); exit(3); }
  *(uint64_t *)(GLOB + 0x800) = (uint64_t)st.st_size;
  close(fd);
}

static const char PIN_STUB[] =
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"tc\"}}\n{\"ie\":0,\"sort\":0}\n"
  "{\"opaque\":{\"all\":[1],\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0,\"value\":0}}\n";
/* is a constant defined whose name ends in one of the pinned operations' names?  (a wrong no: code 17, then repin) */
/* which of pin_w are defined, as a mask (0: nothing pinned is; PIN_ALL: not known).
   One pass over the names, one more for each that matches */
#define PIN_ALL 0x1FF
static int pins_needed(unsigned long n) {
  const char *b = (const char *)INB, *e = b + n; int need = 0;
  if (n > (4UL << 20) || getenv("NM_FULLPINS")) return PIN_ALL;
  static const char t[] = "\"str\":\"";
  for (const char *p = b; (p = memmem(p, (size_t)(e - p), t, sizeof t - 1)); ) {
    const char *w = p + sizeof t - 1; int i = -1;
    for (int k = 0; k < (int)(sizeof pin_w / sizeof *pin_w); k++) {
      size_t m = strlen(pin_w[k]);
      if (*w == *pin_w[k] && (size_t)(e - w) > m && w[m] == '"' && !memcmp(w, pin_w[k], m)) { i = k; break; }
    }
    if (i >= 0) {
      if (!(need >> i & 1)) {
        const char *l = p; while (l > b && l[-1] != '\n') l--;
        if (p - l < 7 || memcmp(l, "{\"in\":", 6)) return PIN_ALL;   /* another spelling */
        char d[64]; int m = snprintf(d, sizeof d, "\"name\":%lu,\"", strtoul(l + 6, NULL, 10));
        for (const char *q = p; (q = memmem(q, (size_t)(e - q), d, (size_t)m)); q += m)
          if (e - q <= m + 2 || memcmp(q + m, "us\"", 3)) { need |= 1 << i; break; }   /* not in {"const":{"name":N,"us":..}} */
      }
    }
    p = w;
  }
  return need;
}
/* the parts of the pin file (tools/pin_subset.py), beside it, the smallest first: the first one that has all that is
   needed is taken; one that is missing is not used */
static const struct { int has; const char *name; } PIN_PARTS[] = {
  {0x0C0, "-shift"}, {0x004, "-gcd"}, {0x002, "-mod"}, {0x003, "-divmod"}, {0x008, "-land"}, {0x010, "-lor"},
  {0x020, "-xor"}, {0x103, "-divmodstr"}};
static int pin_file(const char *part) {
  char path[4096]; const char *w = getenv("NM_PINS"); size_t n = w ? strlen(w) : 0;
  if (n < 7 || n > 4000 || strcmp(w + n - 7, ".ndjson")) return 0;
  snprintf(path, sizeof path, "%.*s%s.ndjson", (int)(n - 7), w, part);
  int fd = open(path, O_RDONLY); struct stat st;
  if (fd < 0) return 0;
  int ok = fstat(fd, &st) == 0 && S_ISREG(st.st_mode) && st.st_size > 0 && (unsigned long)st.st_size + 4096 <= AUXLIM
    && mmap((void *)AUXT, (size_t)st.st_size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_FIXED, fd, 0) == (void *)AUXT;
  close(fd);
  if (ok) *(uint64_t *)(GLOB + 0x800) = (uint64_t)st.st_size;
  return ok;
}
static int pin_map(int need) {
  size_t k = 0; while (k < sizeof PIN_PARTS / sizeof *PIN_PARTS && (need & ~PIN_PARTS[k].has)) k++;
  if (k == sizeof PIN_PARTS / sizeof *PIN_PARTS || !pin_file(PIN_PARTS[k].name)) return 0;
  pin_has = PIN_PARTS[k].has; return 1;
}
/* A small input: every set, but without the proofs (tools/pin_subset.py +SLOTS).  Few small inputs define the operations
   as the pins do; for one that does (G_PN_WANT) the program is run once more with the proofs */
#define PIN_LIGHT "-light"
#define SMALL_IN 65536

/* The first five words of the heap, as the compiler's theorem asks for them (panInstalled): where the bitmaps and the
   code end and where the room behind them ends.  cake_main reads them; the compiler's start-up code for Pancake
   programs does not write them.  tests/heap_words.py checks them in the running program */
static void heap_words(void **h) {
#ifndef PNK_C
  h[0] = &cake_bitmaps;
  h[1] = &cake_bitmaps_buffer_begin;
  h[2] = &cake_bitmaps_buffer_end;
  h[3] = &cake_codebuffer_begin;
  h[4] = &cake_codebuffer_end;
#else
  (void)h;
#endif
}

int main(int argc, char **argv) {
  main_argv = argv;
  unsigned long end = MEM_END_DEFAULT;
  /* What the compiler's theorem asks for: the program's memory is the heap that is handed to it, and the
     stack follows it.  The first page is for the words that cake_main reads at the start of the heap (heap_words). */
  unsigned long stack = (getenv("PNK_STACK_MIB") ? strtoul(getenv("PNK_STACK_MIB"), 0, 10) : 4096) << 20, lo0 = MEM_LO - 4096;
  stack += 256UL << 10;   /* (see the huge pages below) */
  char *m = mmap((void *)lo0, end - lo0 + stack, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_FIXED_NOREPLACE, -1, 0);
  if (m != (char *)lo0) {
    /* the fixed range is occasionally taken by a randomised mapping of the process itself (observed
       about once in 50 starts): start again once with address randomisation off */
    if (errno == EEXIST && !getenv("NM_NORAND")) {
      setenv("NM_NORAND", "1", 1);
      personality(ADDR_NO_RANDOMIZE);
      execv("/proc/self/exe", argv);
    }
    perror("mmap memory"); return 3;
  }
  /* NM_THP=spec: ask for transparent huge pages on parts of the range (measurement of the address-translation
     cost; no meaning for the program).  spec = comma list of lo-hi in GiB, e.g. 1-64,99-101 */
  { const char *t = getenv("NM_THP");
    if (t && t[0] == '0' && !t[1]) t = 0;   /* NM_THP=0 switches the program's own hints off (ffihuge) */
    while (t && *t) { char *e; double dlo = strtod(t, &e); if (*e != '-') break; double dhi = strtod(e + 1, &e);
      /* (fractions of a GiB allowed; rounded inwards to 2 MiB) */
      unsigned long lo = ((unsigned long)(dlo * 512.0 + 0.999)) << 21, hi = ((unsigned long)(dhi * 512.0)) << 21;
      if (hi > lo && hi <= end) madvise((void *)lo, hi - lo, MADV_HUGEPAGE);
      t = *e == ',' ? e + 1 : 0; } }
  int fd = argc > 1 ? open(argv[1], O_RDONLY) : 0;
  struct stat st;
  if (fd < 0 || fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) { fprintf(stderr, "usage: %s export.ndjson\n", argv[0]); return 3; }
  if ((unsigned long)st.st_size + 4096 > IN_MAX) { fprintf(stderr, "input too large\n"); return 3; }
  thp_start((unsigned long)st.st_size);
  /* the hash table of the persistent nodes (NHCB, 2 GiB at 99 GiB): filled densely from its start and read at
     random, like the stores of @huge */
  { const char *t = getenv("NM_THP"); if (!(t && t[0] == '0' && !t[1]) && !thp_managed) { unsigned long sk = st.st_size < (512L << 10) ? 4UL << 20 : 0;   /* (a small input has few nodes) */
    madvise((void *)((99UL << 30) + sk), (2UL << 30) - sk, MADV_HUGEPAGE);
    /* the pool of the large numbers behind its first 4 MiB: few inputs come so far, and those write it from end to end */
    if (end >= (312UL << 30)) madvise((void *)((296UL << 30) + (4UL << 20)), (16UL << 30) - (4UL << 20), MADV_HUGEPAGE); } }
  /* the cells of the head machine (4 GiB at 247 GiB, src/12_red_m.pk) are written from the start on and dropped all at
     once; the stack is used from its end down.  The first 256 KiB of both are on small pages, for the inputs that
     need no more (the cells begin 256 KiB before the second 2 MiB of their room); the rest on huge ones */
  { const char *t = getenv("NM_THP");
    if (!(t && t[0] == '0' && !t[1]) && !thp_managed) {
      madvise((void *)((247UL << 30) + (2UL << 20)), (4UL << 30) - (2UL << 20), MADV_HUGEPAGE);
      madvise((void *)(end + (2UL << 20)), (stack & ~0x1FFFFFUL) - (2UL << 20), MADV_HUGEPAGE);   /* (its lowest word is written at the start) */
      /* the first 2 MiB of these are written by every input with something to check: the rows of the values (4 GiB,
         2 GiB), the frames' rows (134), the tables of the values, frames and memo rows and these rows (2 GiB apart
         from 169 GiB on, 258 MiB behind their start).  (An input below 64 KiB mostly needs little of them, and giving
         out a large page takes longer than that: only the values' second rows, the frames' rows and the first table) */
      static const unsigned first2[] = {2 * 512, 4 * 512, 134 * 512, 169 * 512 + 129, 171 * 512 + 129, 173 * 512 + 129, 175 * 512 + 129};
      for (size_t i = 0; i < sizeof first2 / sizeof *first2; i++) {
        if (st.st_size < 65536 && (i < 1 || i > 3)) continue;
        unsigned long a = (unsigned long)first2[i] << 21;
        madvise((void *)a, 2UL << 20, MADV_HUGEPAGE);
        if (i >= 3 && i < 6) thp_touch(a, a + 1);
      }
      /* larger inputs: the spines and the nodes' hash table; from 1 MiB on also the rows of the nodes, of the
         input's numbers for them, and of the core on shared terms (232) */
      static const unsigned char full[] = {32, 99, 131, 133, 232};
      if (st.st_size >= 65536) for (size_t i = 0; i < (st.st_size >= (1L << 20) ? sizeof full : 2); i++) madvise((void *)((unsigned long)full[i] << 30), 2UL << 20, MADV_HUGEPAGE);
      /* (one process: 2 MiB of the hash table hold the nodes of about 1 MiB of input; before a fork they would be copied) */
      if (st.st_size >= (512L << 10) && st.st_size < (2L << 20)) thp_touch(99UL << 30, (99UL << 30) + (st.st_size >= (1L << 20) ? 4UL << 20 : 1));
    } }
  if (st.st_size > 0 && mmap((void *)INB, (size_t)st.st_size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_FIXED, fd, 0) != (void *)INB) { perror("mmap input"); return 3; }
  *(uint64_t *)GLOB = (uint64_t)st.st_size;
  in_size = (unsigned long)st.st_size;
  if (hopeless_input()) { printf("nm-pancake: rejected: the input is not JSON text (UTF-8) with strings of whole characters and lower-case hexadecimal byte arrays\n"); return 1; }
  if (!getenv("NM_RESPELL") && other_spelling()) setenv("NM_RESPELL", "1", 1);
  *(uint64_t *)G_RESPELL = getenv("NM_RESPELL") != NULL;
  int need = pins_needed((unsigned long)st.st_size);
  if (need == 0) { pin_part = 1; memcpy((void *)AUXT, PIN_STUB, sizeof PIN_STUB - 1); *(uint64_t *)(GLOB + 0x800) = sizeof PIN_STUB - 1; }
  else if (st.st_size < SMALL_IN && !getenv("NM_FULLPINS") && pin_file(PIN_LIGHT)) pin_part = 3;
  else if (pin_map(need)) pin_part = 2;
  else map_aux("NM_PINS", "pins.ndjson");
  if (getenv("NM_ISTAT")) perf_init();   /* the instruction split (two reads of the counter per record) only on request */
  pool_stat("start");
  cml_heap = m; cml_stack = (void *)end; cml_stackend = (void *)(end + stack);
  heap_words((void **)m);
  cml_main();
  return 4;
}

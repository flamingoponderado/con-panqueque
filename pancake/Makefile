# Pancake programs, compiled by Flapjack's verified x86-64 compiler (`x64main`, `turbo` branch).
#   make checker_pool   # the new core (nm/): build/nm.  The Lean Kernel Arena's entry names this target.
#   make port_pool      # the con-leche port, with a pool of processes: build/port_pool
#   make            # build/count, the milestone-0 program
#   make test       # run it
#   make COMPILER=cake ...   # use the original CakeML compiler (`cake --pancake`) instead
# Everything below but `checker_pool` is about the con-leche port; the new core has its own nm/Makefile.
#
# x64main's end-to-end correctness (x64CLIOutput_correct, panToTargetCompileSemanticsX64,
# panToTargetCompileSemanticsX64Executable) builds at FLAPJACK_REV with axioms propext,
# Classical.choice, Quot.sound.  The turbo optimizations and their proofs are listed in
# docs/TURBO-OPTIMIZATIONS.md of that revision.  The code runs about 10-20 % faster than cake's.
# To reuse an existing build: make X64MAIN=/path/to/flapjack/.lake/build/bin/x64main ...

COMPILER ?= x64main
FLAPJACK_URL = https://github.com/flamingoponderado/flapjack.git
FLAPJACK_REV = 523368a19cdc3bd2c275d6575c6ebc72779d2e62
X64MAIN ?= $(B)/x64main

CAKE_VERSION = v3479
CAKE_SHA256  = e110bfcba19d6524ee4748608a67a275647445a048928cf623c2c9a973e31c9a
CAKE_URL     = https://github.com/CakeML/cakeml/releases/download/$(CAKE_VERSION)/cake-x64-64.tar.gz
CC     ?= cc
# cake's default register allocator (IRC, `--reg_alg=2`): about 6 min for the checker, and its code is about
# 25-30 % faster than linear scan's (`--reg_alg=4`, which spills every live variable to the stack frame;
# round 16, ConPanqueque/T/Ind/GENERAL.md).
CAKEFLAGS ?= --reg_alg=2
CAKEHEAP  ?= 4000
CFLAGS ?= -O2
# Static linking saves about 0.14 ms of start-up per run.  It needs a static C library; where there is
# none (Nix's shell, for example) the binary is linked dynamically.
ifeq ($(origin LDFLAGS),undefined)
LDFLAGS := $(shell echo 'int main(void){return 0;}' | $(CC) -static -no-pie -x c - -o /dev/null 2>/dev/null && echo -static) -no-pie
endif
B       = build

all: $(B)/count

# The checker: ../scripts/Emit.lean prints the verified program to checker.pnk.
checker.pnk:
	cd .. && lake env lean scripts/Emit.lean

checker: $(B)/checker

$(B)/checker: $(B)/checker.S ffi_checker.c
	$(CC) $(CFLAGS) $(LDFLAGS) -o $@ $< ffi_checker.c

# The new core.  Its compiler is another revision of Flapjack (nm/Makefile), cloned to build/flapjack; to reuse
# an existing build of it: make checker_pool X64MAIN=/path/to/x64main
checker_pool: | $(B)
	$(MAKE) -C nm B=../$(B) ../$(B)/nm

# The port's pool program: ../scripts/EmitPool.lean prints it to checker_pool.pnk (PNK_JOBS workers).
checker_pool.pnk:
	cd .. && lake env lean scripts/EmitPool.lean

port_pool: $(B)/port_pool

$(B)/port_pool: $(B)/checker_pool.S ffi_checker.c
	$(CC) $(CFLAGS) $(LDFLAGS) -o $@ $< ffi_checker.c

$(B):
	mkdir -p $(B)

# Flapjack at the pinned revision, built separately from ../deps/flapjack (the proofs' dependency).
$(B)/flapjack-port: | $(B)
	git clone $(FLAPJACK_URL) $@.tmp
	cd $@.tmp && git checkout --detach $(FLAPJACK_REV)
	mv $@.tmp $@

$(B)/x64main: | $(B)/flapjack-port
	cd $(B)/flapjack-port && (lake exe cache get || true) && lake build x64main
	cp $(B)/flapjack-port/.lake/build/bin/x64main $@

$(B)/cake-x64-64.tar.gz: | $(B)
	curl -fsSL -o $@.tmp $(CAKE_URL)
	echo "$(CAKE_SHA256)  $@.tmp" | sha256sum -c -
	mv $@.tmp $@

$(B)/cake: $(B)/cake-x64-64.tar.gz
	tar -xzf $< -C $(B)
	$(MAKE) -C $(B)/cake-x64-64 cake
	cp $(B)/cake-x64-64/cake $@

ifeq ($(COMPILER),cake)
$(B)/%.S: %.pnk $(B)/cake
	CML_HEAP_SIZE=$(CAKEHEAP) $(B)/cake --pancake $(CAKEFLAGS) < $< > $@.tmp
	mv $@.tmp $@
else
$(B)/%.S: %.pnk $(X64MAIN)
	$(X64MAIN) < $< > $@.tmp
	mv $@.tmp $@
endif

$(B)/%: $(B)/%.S ffi.c
	$(CC) $(CFLAGS) -o $@ $< ffi.c

test: $(B)/count
	printf hello | $(B)/count > $(B)/count.out
	echo 15 | cmp - $(B)/count.out && echo "count: ok"

.PHONY: all test checker checker_pool port_pool

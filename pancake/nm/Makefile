# The new machine's checker.  make X64MAIN=/path/to/x64main   -> build/nm
# x64main: the Pancake compiler Flapjack (branch codegen-437) at FLAPJACK_REV.  Without X64MAIN it is cloned and
# built here with lake (about 9 GB; build/flapjack can be deleted afterwards).  `make -C .. checker_pool` runs
# this file with B=../build, for ../../scripts/arena-run.sh.
# layout.txt: which branches the compiler puts behind their function, from a branch profile.  Not trusted: the
# compiler's theorem holds for every such file.  To renew it after a change: scripts/layout-hints.py there.
FLAPJACK_URL = https://github.com/flamingoponderado/flapjack.git
FLAPJACK_REV = 27ac59ad00ef6987da94a31f458e81cf73cbb135
B = build
# named by its revision, so that a new one is built when the revision changes
X64NM = $(B)/x64main-$(FLAPJACK_REV)
X64MAIN ?= $(X64NM)
CC ?= gcc
CFLAGS ?= -O2
# static where the C library allows it; never position-independent (the program's addresses are fixed)
ifeq ($(origin LDFLAGS),undefined)
LDFLAGS := $(shell echo 'int main(void){return 0;}' | $(CC) -static -no-pie -x c - -o /dev/null 2>/dev/null && echo -static) -no-pie
endif
SRC = $(sort $(filter-out src/50_fe_%.pk src/11_eval.pk,$(wildcard src/*.pk)) src/11_eval.pk $(GEN))
GEN = src/50_fe_0defs.pk src/50_fe_1node.pk src/50_fe_2lines.pk src/50_fe_3rec.pk src/50_fe_4ind.pk
RT = rt/ffi.c rt/ffi_fe.c

# rt/nm_start.S includes $(B)/nm.S
$(B)/nm: $(B)/nm.S rt/nm_start.S $(RT) rt/reuse.h
	$(CC) $(CFLAGS) $(LDFLAGS) -I$(B) -o $@ rt/nm_start.S $(RT)
$(B)/nm.S: $(B)/nm.pnk layout.txt | $(X64MAIN)
	$(X64MAIN) --layout layout.txt < $< > $@.tmp 2> $(B)/nm.err || (grep -v '^warning' $(B)/nm.err | head -20; false)
	mv $@.tmp $@
$(B)/nm.pnk: $(SRC) tools/pp.py
	@mkdir -p $(B)
	python3 tools/pp.py $@ $(SRC)
src/11_eval.pk: src/11_eval.pkt tools/dup.py
	python3 tools/dup.py src/11_eval.pkt src/11_eval.pk
$(X64NM):
	@mkdir -p $(B)
	test -d $(B)/flapjack || (git clone $(FLAPJACK_URL) $(B)/flapjack.tmp && mv $(B)/flapjack.tmp $(B)/flapjack)
	cd $(B)/flapjack && (git cat-file -e $(FLAPJACK_REV) 2>/dev/null || git fetch origin) && git checkout --detach $(FLAPJACK_REV) && (lake exe cache get || true) && lake build x64main
	cp $(B)/flapjack/.lake/build/bin/x64main $@
# the front end's readers, from their templates
gen:
	python3 fe/gen.py
# verdicts on files with indices beyond the tables; the memory and the registers when the program starts
test: $(B)/nm
	python3 tests/big_index.py $(B)/nm
	python3 tests/heap_words.py $(B)/nm
clean:
	rm -rf $(B)
.PHONY: gen test clean

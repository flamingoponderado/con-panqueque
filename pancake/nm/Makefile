# The new machine's checker.  make X64MAIN=/path/to/x64main   -> build/nm
# x64main: the Pancake compiler Flapjack (branch codegen-437, commit 27ac59ad00), `lake build x64main`
# layout.txt: which branches the compiler puts behind their function, from a branch profile.  Not trusted: the
# compiler's theorem holds for every such file.  To renew it after a change: scripts/layout-hints.py there.
X64MAIN ?= x64main
CC ?= gcc
CFLAGS ?= -O2
B = build
SRC = $(sort $(filter-out src/50_fe_%.pk src/11_eval.pk,$(wildcard src/*.pk)) src/11_eval.pk $(GEN))
GEN = src/50_fe_0defs.pk src/50_fe_1node.pk src/50_fe_2lines.pk src/50_fe_3rec.pk src/50_fe_4ind.pk
RT = rt/ffi.c rt/ffi_fe.c

$(B)/nm: $(B)/nm.S $(RT) rt/reuse.h
	$(CC) $(CFLAGS) -static -no-pie -o $@ $(B)/nm.S $(RT)
$(B)/nm.S: $(B)/nm.pnk layout.txt
	$(X64MAIN) --layout layout.txt < $< > $@.tmp 2> $(B)/nm.err || (grep -v '^warning' $(B)/nm.err | head -20; false)
	mv $@.tmp $@
$(B)/nm.pnk: $(SRC) tools/pp.py
	@mkdir -p $(B)
	python3 tools/pp.py $@ $(SRC)
src/11_eval.pk: src/11_eval.pkt tools/dup.py
	python3 tools/dup.py src/11_eval.pkt src/11_eval.pk
# the front end's readers, from their templates
gen:
	python3 fe/gen.py
clean:
	rm -rf $(B)
.PHONY: gen clean

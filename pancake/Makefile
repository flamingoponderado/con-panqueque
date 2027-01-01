# The checker's executable, build/nm:
#   make checker_pool        # the default.  The Lean Kernel Arena's entry names this target: keep it.
# nm/Makefile does the work.  It clones the revision of Flapjack that it names to build/flapjack and builds the
# compiler x64main there; to use an existing build of it: make checker_pool X64MAIN=/path/to/x64main
B = build

checker_pool:
	$(MAKE) -C nm B=../$(B) ../$(B)/nm

# the runtime's regression tests
test: checker_pool
	python3 nm/tests/big_index.py $(B)/nm
	python3 nm/tests/heap_words.py $(B)/nm

clean:
	rm -rf $(B)

.PHONY: checker_pool test clean

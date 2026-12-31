#!/bin/sh
# Lean Kernel Arena entry point: scripts/arena-run.sh FILE.ndjson.
# Runs the new core, built by `make -C pancake checker_pool`, with $PNK_JOBS processes (default 8; $NM_JOBS,
# the program's own name for it, goes first).
# Exit codes are the arena's: 0 accept, 1 reject, 2 declined; 3 is an abnormal stop, not a verdict.
# The arena's entry names this file, PNK_JOBS and the make target: keep them when the checker changes.
case $0 in */*) d=${0%/*}/../pancake;; *) d=../pancake;; esac
NM_JOBS=${NM_JOBS:-${PNK_JOBS:-8}} NM_PINS="$d/nm/pins/pins.ndjson" exec "$d/build/nm" "$1"

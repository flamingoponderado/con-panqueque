#!/bin/sh
# Lean Kernel Arena entry point: scripts/arena-run.sh FILE.ndjson.
# Runs the pool checker with $PNK_JOBS processes (default 4) from the repository root (the pin file
# is read relative to it). Exit codes are the arena's: 0 accept, 1 reject, 2 declined (an axiom
# con-leche declines; the checker declines at the axiom's record, as con-leche and con-ron do).
cd "$(dirname "$0")/.." || exit 3
PNK_JOBS=${PNK_JOBS:-4} CONPANQUEQUE_PINS=pins/pins.ndjson exec pancake/build/checker_pool < "$1"

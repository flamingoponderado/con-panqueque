#!/bin/sh
# The con-leche port on one file: scripts/arena-run-port.sh FILE.ndjson (the Lean Kernel Arena's entry point
# up to version 0.1.2, then called arena-run.sh).
# Runs the pool checker with $PNK_JOBS processes (default 4) from the repository root (the pin file
# is read relative to it). Exit codes are the arena's: 0 accept, 1 reject, 2 declined (an axiom
# con-leche declines; the checker declines when it reads the axiom, as con-leche and con-ron do).
# The input is opened before the change of directory, so a relative path works; a missing file is
# an error (exit 3), never a decline.
[ -r "$1" ] || { echo "cannot read $1" >&2; exit 3; }
exec < "$1"
cd "$(dirname "$0")/.." || exit 3
PNK_JOBS=${PNK_JOBS:-4} CONPANQUEQUE_PINS=pins/pins.ndjson exec pancake/build/port_pool

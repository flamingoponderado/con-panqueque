#!/bin/sh
# Lean Kernel Arena entry point: arena-run.sh FILE.ndjson, with $NM_JOBS processes (default 8).
# Exit codes are the arena's: 0 accept, 1 reject, 2 declined; 3 is an abnormal stop, not a verdict.
d=$(dirname "$0")
NM_JOBS=${NM_JOBS:-8} NM_PINS="$d/pins/pins.ndjson" exec "$d/build/nm" "$1"

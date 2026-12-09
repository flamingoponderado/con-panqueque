#!/bin/sh
# Lean Kernel Arena entry point: scripts/arena-run.sh FILE.ndjson (run from the repository root).
# Runs the pool checker with $PNK_JOBS processes (default 4); exit 0 accept, 1 reject.
# After a reject only: if the stream declares an axiom con-leche declines (scripts/arena_axioms.py),
# exit 2 (declined), as con-leche and con-ron do. That step never produces an accept.
cd "$(dirname "$0")/.." || exit 3
PNK_JOBS=${PNK_JOBS:-4} CONPANQUEQUE_PINS=pins/pins.ndjson pancake/build/checker_pool < "$1"
rc=$?
if [ "$rc" -eq 1 ]; then
  python3 -I scripts/arena_axioms.py "$1"
  [ "$?" -eq 2 ] && { echo "declined: non-standard axiom" >&2; exit 2; }
fi
exit "$rc"

#!/bin/bash
# newcore/scripts/lift.sh [FILE.pnk]: write the two generated Lean files of the new core's proofs from its
# program text (without FILE: made here from pancake/nm/src).  The text is parsed by the compiler's own
# parser.  The files are not trusted: ConPanqueque/Lift/ImportCheck.lean compares the result with the text.
set -e
cd "$(dirname "$0")/.."
f=${1:-$PWD/build/nm.pnk}
if [ $# = 0 ]; then
  mkdir -p build
  (cd ../pancake/nm && python3 tools/pp.py ../../newcore/build/nm.pnk $(ls src/*.pk | LC_ALL=C sort))
fi
T=ConPanqueque/Lift/Trial
LAKE_ARTIFACT_CACHE=false lake build Flapjack.Parser Flapjack.Pancake.PanLang.Decl Flapjack.Pancake.PanLang.Prog
lake env lean --run ConPanqueque/Lift/Import.lean "$f" $T/Nm.lean ConPanqueque.Lift.Nm
# two options after line 12 (not with `sed -i`, which macOS spells differently)
{ head -n 12 $T/NmLift.lean; echo 'set_option maxErrors 1000'; echo 'set_option maxHeartbeats 0'; tail -n +13 $T/NmLift.lean; } > build/NmLift.tmp
mv build/NmLift.tmp $T/NmLift.lean

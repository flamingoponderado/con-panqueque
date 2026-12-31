#!/bin/bash
# scripts/generate.sh: write the two generated Lean files, ConPanqueque/Lift/Checker/Nm.lean and NmLift.lean, from the
# text of the checker's program (pancake/nm/src), if the program or the generator has changed.  `lake build` runs it
# (the target `generated`).  The text is parsed by the compiler's own parser.  The files are not trusted:
# ConPanqueque/Lift/ImportCheck.lean compares them with the text, build/nm.pnk.
set -e
cd "$(dirname "$0")/.."
ulimit -s unlimited 2>/dev/null || true
if [ ! -f deps/con-leche/lakefile.toml ] || [ ! -f deps/flapjack/lakefile.toml ]; then
  echo "the submodules are missing: git submodule update --init" >&2; exit 1
fi
mkdir -p build
(cd pancake/nm && python3 tools/pp.py ../../build/nm.pnk $(ls src/*.pk | LC_ALL=C sort))
stamp=$(cat build/nm.pnk ConPanqueque/Lift/Import.lean scripts/generate.sh lake-manifest.json lean-toolchain | sha256sum)
T=ConPanqueque/Lift/Checker
if [ -f $T/Nm.lean ] && [ -f $T/NmLift.lean ] && [ "$(cat build/generated.stamp 2>/dev/null)" = "$stamp" ]; then
  exit 0
fi
rm -f build/generated.stamp
LAKE_ARTIFACT_CACHE=false lake build Flapjack.Parser Flapjack.Pancake.PanLang.Decl Flapjack.Pancake.PanLang.Prog
lake env lean --run ConPanqueque/Lift/Import.lean build/nm.pnk $T/Nm.lean ConPanqueque.Lift.Nm
# two options after line 12 (not with `sed -i`, which macOS spells differently)
{ head -n 12 $T/NmLift.lean; echo 'set_option maxErrors 1000'; echo 'set_option maxHeartbeats 0'; tail -n +13 $T/NmLift.lean; } > build/NmLift.tmp
mv build/NmLift.tmp $T/NmLift.lean
echo "$stamp" > build/generated.stamp

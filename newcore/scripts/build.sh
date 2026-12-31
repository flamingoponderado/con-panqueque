#!/bin/bash
# newcore/scripts/build.sh: everything of this package.  Makes the two generated files if the program or their
# generator has changed (lift.sh), then `lake build`.  Called by `lake build` in the directory above.
# With --generate it only makes the two files.
set -e
cd "$(dirname "$0")/.."
ulimit -s unlimited 2>/dev/null || true
if [ ! -f deps/con-leche/lakefile.toml ] || [ ! -f deps/flapjack/lakefile.toml ]; then
  echo "newcore: the submodules are missing: git submodule update --init" >&2; exit 1
fi
[ -d .lake/packages/mathlib/.lake/build ] || lake exe cache get   # else Lake would compile Mathlib
mkdir -p build
(cd ../pancake/nm && python3 tools/pp.py ../../newcore/build/nm.pnk $(ls src/*.pk | LC_ALL=C sort))
stamp=$(cat build/nm.pnk ConPanqueque/Lift/Import.lean scripts/lift.sh lake-manifest.json lean-toolchain | sha256sum)
T=ConPanqueque/Lift/Trial
if [ ! -f $T/Nm.lean ] || [ ! -f $T/NmLift.lean ] || [ "$(cat build/lift.stamp 2>/dev/null)" != "$stamp" ]; then
  rm -f build/lift.stamp
  scripts/lift.sh
  echo "$stamp" > build/lift.stamp
fi
[ "$1" = --generate ] || exec lake build

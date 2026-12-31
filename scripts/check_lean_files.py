#!/usr/bin/env python3
"""Check that `lake build` builds every Lean file of the repository.

    scripts/check_lean_files.py            every tracked *.lean file belongs to a default target
    scripts/check_lean_files.py --built    ... and has been built

The files are those that git tracks here (not the submodules'), but for the Lakefile, and the two generated ones.  The
modules are what Lake itself lists for the default targets.  Lake can list them only when the generated files are
there, so they are made first (`lake build generated`).  Prints what is missing; exit code 1 then.
"""
import json, os, subprocess, sys, tempfile, tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GENERATED = ["ConPanqueque/Lift/Checker/Nm.lean", "ConPanqueque/Lift/Checker/NmLift.lean"]


def run(*cmd):
    return subprocess.run(cmd, cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True).stdout


def config():
    with tempfile.TemporaryDirectory() as t:
        out = os.path.join(t, "lakefile.toml")
        run("lake", "translate-config", "toml", out)
        return tomllib.load(open(out, "rb"))


def main():
    built = "--built" in sys.argv[1:]
    run("lake", "build", "generated")
    files = set(run("git", "ls-files", "*.lean").split()) - {"lakefile.lean"} | set(GENERATED)
    c = config()
    covered = {}  # file -> its compiled form
    for lib in c["lean_lib"]:
        if lib["name"] in c["defaultTargets"]:
            out = run("lake", "query", "--json", lib["name"] + ":modules")
            for m in json.loads(out.splitlines()[-1]):
                p = m.replace(".", "/")
                covered[os.path.normpath(os.path.join(lib.get("srcDir", "."), p + ".lean"))] = \
                    os.path.join(".lake/build/lib/lean", p + ".olean")
    bad = sorted(files - covered.keys())
    for f in bad:
        print(f"not built by `lake build`: {f}")
    if built:
        old = sorted(f for f in files & covered.keys() if not os.path.exists(os.path.join(ROOT, covered[f])))
        for f in old:
            print(f"no compiled form of {f}: {covered[f]}")
        bad += old
    if bad:
        sys.exit(1)
    print(f"`lake build` {'has built' if built else 'builds'} all {len(files)} Lean files")


main()

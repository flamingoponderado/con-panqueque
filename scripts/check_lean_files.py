#!/usr/bin/env python3
"""Check that `lake build` in the repository's root builds every Lean file of the repository.

    scripts/check_lean_files.py            every tracked *.lean file belongs to a default target
    scripts/check_lean_files.py --built    ... and has been built

The files are those that git tracks here (not the submodules'), but for the Lake files, and the generated ones.  The
modules are what Lake itself lists for the default targets of the two packages; the root's default targets must have
`all` among them, the target that builds the second package.  Lake can list newcore's modules only when the generated
files are there, so they are made first if they are missing.  Prints what is missing; exit code 1 then.
"""
import json, os, subprocess, sys, tempfile, tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PACKAGES = [".", "newcore"]
GENERATED = ["newcore/ConPanqueque/Lift/Trial/Nm.lean", "newcore/ConPanqueque/Lift/Trial/NmLift.lean"]


def run(cmd, cwd):
    return subprocess.run(cmd, cwd=cwd, check=True, stdout=subprocess.PIPE, text=True).stdout


def config(package):
    d = os.path.join(ROOT, package)
    if os.path.exists(os.path.join(d, "lakefile.lean")):
        with tempfile.TemporaryDirectory() as t:
            out = os.path.join(t, "lakefile.toml")
            run(["lake", "translate-config", "toml", out], d)
            return tomllib.load(open(out, "rb"))
    return tomllib.load(open(os.path.join(d, "lakefile.toml"), "rb"))


def main():
    built = "--built" in sys.argv[1:]
    if not all(os.path.exists(os.path.join(ROOT, f)) for f in GENERATED):
        subprocess.run([os.path.join(ROOT, "newcore/scripts/build.sh"), "--generate"], check=True)
    files = set(run(["git", "ls-files", "*.lean"], ROOT).split()) | set(GENERATED)
    files = {f for f in files if os.path.basename(f) != "lakefile.lean"}
    covered = {}  # file -> its compiled form
    for package in PACKAGES:
        c = config(package)
        default = c["defaultTargets"]
        if package == "." and "all" not in default:
            sys.exit("the root's default targets do not have `all`")
        for lib in c["lean_lib"]:
            if lib["name"] in default:
                out = run(["lake", "query", "--json", lib["name"] + ":modules"], os.path.join(ROOT, package))
                for m in json.loads(out.splitlines()[-1]):
                    p = m.replace(".", "/")
                    covered[os.path.normpath(os.path.join(package, lib.get("srcDir", "."), p + ".lean"))] = \
                        os.path.normpath(os.path.join(package, ".lake/build/lib/lean", p + ".olean"))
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

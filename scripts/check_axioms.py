#!/usr/bin/env python3
"""Check the axioms of the main theorems, after `lake build`.

    scripts/check_axioms.py

Runs `#print axioms` for the four end theorems.  Exit code 1 if one of them depends on an axiom other than Lean's three
standard ones (`sorry` counts as the axiom `sorryAx`), if one is missing, or if their module is not up to date.
"""
import os, re, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MODULE = "ConPanqueque.Lift.Checker.MachModel"
THEOREMS = ["ConPanqueque.Lift.Front." + t for t in ("mach_json_model", "mach_no_False", "mach_pool_json_model", "mach_pool_no_False")]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def axioms(module, theorems):
    """theorem -> its axioms, as `#print axioms` in a file that imports the module says; and Lean's whole output"""
    text = f"import {module}\n" + "".join(f"#print axioms {t}\n" for t in theorems)
    with tempfile.TemporaryDirectory() as d:
        file = os.path.join(d, "Axioms.lean")
        with open(file, "w") as o:
            o.write(text)
        # not `lake env lean`: compiled modules may be in Lake's cache only, where `lean` does not look
        r = subprocess.run(["lake", "lean", file], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    found = {t: set() for t in re.findall(r"'([^']+)' does not depend on any axioms", r.stdout)}
    for t, a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", r.stdout):
        found[t] = {x.strip() for x in a.split(",")}
    return found, r.returncode, r.stdout + r.stderr[-3000:]


def main():
    # (Lake repeats the warnings of all modules, which are not of interest here)
    if subprocess.run(["lake", "build", "--no-build", MODULE], cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
        sys.exit(f"{MODULE} is not up to date: run `lake build` first")
    found, code, out = axioms(MODULE, THEOREMS)
    bad = code != 0
    for t in THEOREMS:
        if t not in found:
            print(f"no answer about {t}")
            bad = True
        elif found[t] - ALLOWED:
            print(f"{t} depends on {', '.join(sorted(found[t] - ALLOWED))}")
            bad = True
    if bad:
        sys.exit("Lean's output:\n" + out)
    print(f"the {len(THEOREMS)} main theorems depend on no axioms but {', '.join(sorted(ALLOWED))}")


if __name__ == "__main__":
    main()

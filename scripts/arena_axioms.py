#!/usr/bin/env python3
"""Exit 2 if a lean4export NDJSON stream declares an axiom that con-leche declines:
any axiom other than the standard ones (propext, Classical.choice, Quot.sound),
the compiler-trust family (Lean.trustCompiler, Lean.ofReduceNat, Lean.ofReduceBool)
and sorryAx, which con-leche and this port handle. Otherwise exit 0.

Used by scripts/arena-run.sh only after the checker has rejected, to report
"declined" (as con-leche and con-ron do for non-standard axioms) instead of
"rejected". It never turns anything into an accept, so it is outside the
theorem and cannot affect soundness."""
import json
import sys

STANDARD = {"propext", "Classical.choice", "Quot.sound",
            "Lean.trustCompiler", "Lean.ofReduceNat", "Lean.ofReduceBool", "sorryAx"}


def main(path: str) -> int:
    names = {}  # name index -> (prefix index, component)
    axioms = []  # name indices of declared axioms
    with open(path, "rb") as f:
        for raw in f:
            if raw.startswith(b'{"in"') or b'"in":' in raw[:12]:
                j = json.loads(raw)
                if "in" in j:
                    part = j.get("str") or j.get("num")
                    if part is not None:
                        names[j["in"]] = (part["pre"], str(part.get("str", part.get("i", ""))))
            elif raw.startswith(b'{"axiom"'):
                axioms.append(json.loads(raw)["axiom"]["name"])

    def full(i: int) -> str:
        parts = []
        seen = 0
        while i and i in names and seen < 10000:
            pre, s = names[i]
            parts.append(s)
            i = pre
            seen += 1
        return ".".join(reversed(parts))

    return 2 if any(full(a) not in STANDARD for a in axioms) else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))

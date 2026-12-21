#!/usr/bin/env python3
"""Check the Palomar entry Palomar/DockeryLamYan.

1. `Definitions.lean` and `Challenge.lean` have the same imports and a byte-identical block between
   `-- BEGIN DEFINITIONS` and `-- END DEFINITIONS`, so that the Solution (which imports
   `Definitions`) contains the Challenge's definitions exactly.
2. Every theorem named in `comparator.json` has the same docstring and statement (up to `:=`)
   in the Challenge and in the Solution, and its Challenge body is `sorry`.
3. The Challenge imports only Mathlib and stays within Palomar's size limits.
"""
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ENTRY = ROOT / "Palomar" / "DockeryLamYan"


def read(name):
    return (ENTRY / name).read_text(encoding="utf-8")


def imports(text):
    return [l for l in text.splitlines() if re.match(r"^(public )?import ", l)]


def block(text):
    a = text.index("-- BEGIN DEFINITIONS")
    b = text.index("-- END DEFINITIONS")
    return text[a:b]


def theorem(text, short):
    m = re.search(r"(/--(?:(?!-/).)*-/\ntheorem " + re.escape(short) + r"\b.*?:=)(.*?)\n\n",
                  text, re.S)
    if not m:
        return None, None
    return m.group(1), m.group(2).strip()


def main():
    errors = []
    defs, chal, sol = read("Definitions.lean"), read("Challenge.lean"), read("Solution.lean")
    cfg = json.loads(read("comparator.json"))
    if imports(defs) != imports(chal):
        errors.append("Definitions.lean and Challenge.lean import different modules")
    if any(not re.match(r"^public import Mathlib\.", l) for l in imports(chal)):
        errors.append("Challenge.lean imports something other than Mathlib")
    if block(defs) != block(chal):
        errors.append("the definition blocks of Definitions.lean and Challenge.lean differ")
    for name in cfg["theorem_names"]:
        short = name.split(".")[-1]
        cs, cb = theorem(chal, short)
        ss, _ = theorem(sol, short)
        if cs is None or ss is None:
            errors.append(f"{name}: not found in Challenge or Solution")
            continue
        if cs != ss:
            errors.append(f"{name}: statement differs between Challenge and Solution")
        if cb != "sorry":
            errors.append(f"{name}: Challenge body is not `sorry`")
    lines, size = len(chal.splitlines()), len(chal.encode("utf-8"))
    if lines > 1000 or size > 100 * 1024:
        errors.append(f"Challenge.lean exceeds Palomar's limits ({lines} lines, {size} bytes)")
    for e in errors:
        print("ERROR:", e)
    if errors:
        sys.exit(1)
    print(f"Palomar entry OK: {len(cfg['theorem_names'])} theorems, Challenge {lines} lines, "
          f"{size} bytes, imports Mathlib only")


if __name__ == "__main__":
    main()

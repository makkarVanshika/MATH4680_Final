#!/usr/bin/env python3
"""Append (or refresh) an "Axioms used" section at the bottom of each Lean file.

For every `theorem`/`lemma` in a file, adds `#print axioms <FullName>`, where the full name is
the declaration name prefixed by the enclosing `namespace`. The root file `Noether.lean`, which
has no theorems of its own, gets the three main theorems.
Usage: tools/gen_axiom_sections.py   (run from anywhere)
"""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent / "lean"
MARKER = "/-! ## Axioms used"
MAIN = ["Noether.Paper.noether_paper", "Noether.Modern.noether_bound", "Noether.paper_iff_modern"]


def theorem_names(text: str) -> list[str]:
    names, ns = [], []
    for line in text.splitlines():
        if m := re.match(r"namespace\s+(\S+)", line):
            ns.append(m.group(1))
        elif re.match(r"end\s+(\S+)", line) and ns and line.split()[1] == ns[-1]:
            ns.pop()
        elif m := re.match(r"(?:protected\s+)?(?:theorem|lemma)\s+(\S+)", line):
            names.append(".".join(ns + [m.group(1)]))
    return names


def section(names: list[str]) -> str:
    body = "\n".join(f"#print axioms {n}" for n in names)
    return (f"{MARKER}\n\nEvery theorem in this file should depend only on `propext`, "
            f"`Classical.choice` and `Quot.sound` (no `sorryAx`). -/\n\n{body}\n")


for path in [ROOT / "Noether.lean", *sorted((ROOT / "Noether").glob("*.lean"))]:
    text = path.read_text()
    if MARKER in text:
        text = text[: text.index(MARKER)].rstrip() + "\n"
    names = MAIN if path.name == "Noether.lean" else theorem_names(text)
    if names:
        path.write_text(text.rstrip() + "\n\n" + section(names))
        print(f"{path.relative_to(ROOT)}: {len(names)} theorems")

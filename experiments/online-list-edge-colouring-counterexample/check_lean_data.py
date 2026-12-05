"""Check that the data in the Lean formalization are the certificates of this folder (standard
library only).

- `g8Edges` in TruthMines/OnlineListEdgeColouring/Defs.lean is the edge list `G8` of verify.py.
- `g8ListerCert` in ListerCertificate.lean is lister-strategy.txt: one entry per line, with the
  tokens, `true` for `M` and `false` for `R`, and the set `X` or `W`. The Lean entry leaves out
  the uncoloured set `U`, so the script also checks that `U` is the set of vertices with tokens.
- `g8Classes` and `g8Witnesses` in Choosability.lean are the admissible classes and the witnesses
  `(I, d)` of nullstellensatz-witnesses.txt. Each Lean witness also carries a mask `cap`, which
  is not in the file; the Lean check `Witness.valid` validates it.

The Lean kernel checks the data themselves; this script only ties them to the files that the
Python verifiers read.
"""
import ast
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, "..", "..", "TruthMines", "OnlineListEdgeColouring")


def read(path):
    with open(path, encoding="utf-8") as handle:
        return handle.read()


def numbers(text):
    return [int(x) for x in text.replace(",", " ").split()]


def check_edges():
    line = next(l for l in read(os.path.join(HERE, "verify.py")).splitlines() if l.startswith("G8 = "))
    expected = ast.literal_eval(line[len("G8 = "):])
    match = re.search(r"def g8Edges : List \(Fin 8 × Fin 8\) :=\s*\[([^\]]*)\]",
                      read(os.path.join(LEAN, "Defs.lean")))
    found = [tuple(map(int, pair)) for pair in re.findall(r"\((\d+), (\d+)\)", match.group(1))]
    return found == expected, f"g8Edges: {len(found)} edges"


def check_lister():
    expected = []
    for line in read(os.path.join(HERE, "lister-strategy.txt")).splitlines():
        parts = line.split()
        if not parts or parts[0] not in ("M", "R"):
            continue
        kind, uncoloured, x = parts[0], int(parts[1]), int(parts[2])
        tokens = [int(t) for t in parts[3:]]
        if uncoloured != sum(1 << v for v, t in enumerate(tokens) if t != 0):
            return False, f"lister-strategy.txt: U is not the set of vertices with tokens: {line}"
        expected.append((tokens, kind == "M", x))
    found = [(numbers(tok), mark == "true", int(x)) for tok, mark, x in re.findall(
        r"⟨\[([0-9, ]*)\], (true|false), (\d+)⟩", read(os.path.join(LEAN, "ListerCertificate.lean")))]
    return found == expected, f"g8ListerCert: {len(found)} entries"


def check_witnesses():
    classes, expected = None, []
    for line in read(os.path.join(HERE, "nullstellensatz-witnesses.txt")).splitlines():
        parts = line.split()
        if parts and parts[0] == "admissible":
            classes = numbers(" ".join(parts[1:]))
        elif parts and parts[0] == "witness":
            expected.append((int(parts[1]), numbers(" ".join(parts[2:]))))
    text = read(os.path.join(LEAN, "Choosability.lean"))
    found_classes = numbers(re.search(r"def g8Classes : List ℕ := \[([^\]]*)\]", text).group(1))
    found = [(int(i), numbers(d)) for i, d, _cap in re.findall(r"⟨(\d+), \[([0-9, ]*)\], (\d+)⟩", text)]
    ok = classes == found_classes and found == expected
    return ok, f"g8Classes: {len(found_classes)} classes, g8Witnesses: {len(found)} witnesses"


def main():
    failed = False
    for check in (check_edges, check_lister, check_witnesses):
        ok, summary = check()
        print(("ok    " if ok else "FAIL  ") + summary)
        failed = failed or not ok
    if failed:
        print("FAIL: the Lean data differ from the certificates")
        return 1
    print("OK: the Lean data match the certificates")
    return 0


if __name__ == "__main__":
    sys.exit(main())

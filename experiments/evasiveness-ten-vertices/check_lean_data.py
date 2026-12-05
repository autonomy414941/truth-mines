"""Check that the Lean data files are what write_lean_certificate.py writes from the
certificates of this folder (standard library only).

The Lean files are TruthMines/EvasivenessTenVertices/LevelOneData.lean (from
level-one-ten.json) and TwoK5CoreData.lean (from two-k5-core.json). The script writes each
text again and compares it with the file.
"""
import os
import sys

import write_lean_certificate

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, "..", "..", "TruthMines", "EvasivenessTenVertices")
FILES = [("level-one-ten.json", "levelOne", "LevelOneData.lean"),
         ("two-k5-core.json", "twoK5Core", "TwoK5CoreData.lean")]


def main():
    for source, name, target in FILES:
        text, summary = write_lean_certificate.lean_text(os.path.join(HERE, source), name)
        with open(os.path.join(LEAN, target)) as handle:
            if handle.read() != text:
                print(f"FAIL: {target} differs from the text written from {source}")
                return 1
        print(f"{target}: {summary}")
    print("OK: the Lean data files match the certificates")
    return 0


if __name__ == "__main__":
    sys.exit(main())

"""Round a numerical realization to integer points and keep the smallest grid that passes the exact check.

Usage: round_realization.py FACETS IN_JSONL OUT_JSON
The last line of IN_JSONL holds the points (as written by search.py). For N = 10^(2 + i/40), i = 0, 1, ..., 160,
the points are multiplied by N and rounded; the first N whose integer points pass verify.check_realization is
written to OUT_JSON.
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import verify  # noqa: E402


def main():
    facets = verify.parse_facets(Path(sys.argv[1]).read_text())
    with open(sys.argv[2]) as f:
        points = json.loads(f.readlines()[-1])["points"]
    for i in range(161):
        scale = int(10 ** (2 + i / 40))
        rounded = [[round(x * scale) for x in p] for p in points]
        try:
            verify.check_realization(facets, rounded)
        except verify.CheckFailed:
            continue
        with open(sys.argv[3], "w") as f:
            f.write('{"points": [\n' + ",\n".join("  " + json.dumps(p) for p in rounded) + "\n]}\n")
        print("scale", scale, "largest coordinate", max(abs(x) for p in rounded for x in p))
        return 0
    print("no grid up to 10^6 works")
    return 1


if __name__ == "__main__":
    sys.exit(main())

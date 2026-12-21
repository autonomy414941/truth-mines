"""Fail closed if the scalar certificate's formal target or definitions change."""
from hashlib import sha256
from pathlib import Path
import sys

# All project modules in the import closure of the reduction. The two
# upstream modules define the simplex, marginals and admissible tests.
SOURCES = {
    "TruthMines/MaynardEnlargedCeiling/PairBound.lean":
        "44cbb931fa331b61539b3d138bdbacf6b1fb3a951fc73eef983954c459a38706",
    "TruthMines/TwinPrimeActiveTubeBounds/ActiveTubeReduction.lean":
        "cbc5150b48eb0bbc37049a0a31fa5363a0e157cb864edb95ca8027c68b951954",
    "TruthMines/TwinPrimeActiveTubeBounds/Defs.lean":
        "80c90d8b983fd940db4bacdb772c28e5a0d2e8b675d1dfa63b149602c580cd72",
}


def main() -> int:
    root = Path(__file__).resolve().parents[2]
    for name, expected in SOURCES.items():
        path = root / name
        if not path.is_file() or sha256(path.read_bytes()).hexdigest() != expected:
            print(f"Lean source mismatch in {name}", file=sys.stderr)
            return 1
    print("reduction and both upstream Lean dependencies verified")
    return 0


if __name__ == "__main__":
    sys.exit(main())

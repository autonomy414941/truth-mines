"""Fail closed if the scalar certificate's formal target or definitions change."""
from hashlib import sha256
from pathlib import Path
import sys

# All project modules in the import closure of the reduction. The three
# upstream modules define the simplex, marginals and admissible tests.
SOURCES = {
    "TruthMines/MaynardEnlargedCeiling/PairBound.lean":
        "1309fec63421eeb034fe8dd8ad779303596a10b4f9a60ee1bfda9ae8aa48d906",
    "TruthMines/TwinPrimeActiveTubeBounds/ActiveTubeReduction.lean":
        "cc4215e95f2e64583ce0de681d864d9ae77a76a861fa10f0aa50b636fe4e7a31",
    "TruthMines/TwinPrimeActiveTubeBounds/Defs.lean":
        "d7495965fbc984cfefa48e5009bc64743a38202264b1c5fd1d3718d93c5ef735",
    "TruthMines/Core/NumberTheory/Sieve/MaynardVariational.lean":
        "ff646f4c3e5d5883bc3954eee3dedfa2a177c283c77b366f3b2120f9acb1482f",
}


def main() -> int:
    root = Path(__file__).resolve().parents[2]
    for name, expected in SOURCES.items():
        path = root / name
        if not path.is_file() or sha256(path.read_bytes()).hexdigest() != expected:
            print(f"Lean source mismatch in {name}", file=sys.stderr)
            return 1
    print("reduction and all three upstream Lean dependencies verified")
    return 0


if __name__ == "__main__":
    sys.exit(main())

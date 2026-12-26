"""Fail closed if the scalar certificate's formal target or definitions change."""
from hashlib import sha256
from pathlib import Path
import sys

# All project modules in the import closure of the reduction. The upstream
# modules define the simplex, marginals, admissible tests, and statement.
SOURCES = {
    "TruthMines/Results/MaynardEnlargedCeiling/Statement.lean":
        "784f1c308ab8949168f1bc0c9dd56f4ced4021baabb1a30fcc64f7399a23ff3c",
    "TruthMines/Results/MaynardEnlargedCeiling/Solution.lean":
        "96fdca0737882ef99cc6e29841153c70d1ec938da318318a945f121232f6053f",
    "TruthMines/Results/MaynardEnlargedCeiling/PairBound.lean":
        "2955bce92898ccc34e3a7afc88576a89f8bc5be2d5e2452d584bb47a443a766c",
    "TruthMines/Results/TwinPrimeActiveTubeBounds/ActiveTubeReduction.lean":
        "2c8e3792bc9dde84307ccd577ae069d4101ef30bab14d837750e1a32bfdc2f14",
    "TruthMines/Results/TwinPrimeActiveTubeBounds/Statement.lean":
        "57ff344b6a1dc1669d21473c3ebe7e456d4c3a92d7f5cdff2f0933ea3353314f",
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
    print("reduction and all upstream Lean dependencies verified")
    return 0


if __name__ == "__main__":
    sys.exit(main())

"""Write the DIMACS formula for a preload and a saved list of cycle witnesses."""

import argparse
import shutil
import sys
from pathlib import Path

from verify_exchanges import FixedCycle, witness_clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base_cnf", type=Path, help="DIMACS from a zero-round run")
    parser.add_argument("witnesses", type=Path, help="one alternate cycle per line")
    parser.add_argument("order", type=int, choices=range(5, 23))
    parser.add_argument("mode", choices=("single", "orbit"))
    args = parser.parse_args()

    fixed = FixedCycle(args.order)
    clauses = []
    with args.witnesses.open() as witnesses:
        for raw in witnesses:
            walk = tuple(map(int, raw.split()))
            images = witness_clauses(fixed, walk, args.mode)
            # The C++ search orders the supports by their positive chord IDs.
            clauses.extend(sorted((image[::-1] for image in images), reverse=True))

    with args.base_cnf.open() as base:
        header = base.readline().split()
        if len(header) != 4 or header[:2] != ["p", "cnf"]:
            raise ValueError("bad DIMACS header")
        variables, count = map(int, header[2:])
        if variables != len(fixed.ids):
            raise ValueError("wrong variable count")
        print("p cnf", variables, count + len(clauses))
        shutil.copyfileobj(base, sys.stdout)
    for clause in clauses:
        print(*clause, 0)


if __name__ == "__main__":
    main()

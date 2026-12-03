"""Replay the independent window model and check every Boolean refutation."""

import argparse
from collections import Counter
from multiprocessing import Pool
from pathlib import Path

from cdcl import rup_check
from hsgeom import Arc, Instance, STARTS


def classify(word):
    counts = Counter()
    for start in STARTS:
        arc = Arc(word, start)
        if arc.status in ("tangent-mismatch", "parity-mismatch", "meet-mismatch",
                          "self-intersection"):
            counts[arc.status] += 1
            continue
        if arc.status != "ok":
            raise ValueError(f"unrecognized arc status {arc.status}")
        # Drop the optional opposite-odd implication at shared exterior corners.
        # Both neighboring even endpoints are already constrained by the arc.
        arc.meets = [entry for entry in arc.meets if entry[0] == "u"]
        instance = Instance(arc, 3, planar=False)
        result, _ = instance.run()
        if result == "UNSAT":
            valid, reason = rup_check(instance.clauses, instance.solver.proof)
            if not valid:
                raise ValueError(f"invalid refutation for {word}, {start}: {reason}")
        counts[result] += 1
    return word, counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    for word in ("0", "1", "2", "1001", "2002"):
        _, result = classify(word)
        if not result["SAT"]:
            raise ValueError(f"feasible negative control rejected: {word}")
    total = Counter()
    words = args.catalogue.read_text().split()
    with Pool(args.jobs) as pool:
        for word, result in pool.imap_unordered(classify, words, chunksize=4):
            if result["SAT"] or result["UNKNOWN"]:
                raise ValueError(f"failed to exclude {word}: {result}")
            total.update(result)
    print(f"{len(words)} forbidden patterns, five feasible controls, {dict(sorted(total.items()))}")


if __name__ == "__main__":
    main()

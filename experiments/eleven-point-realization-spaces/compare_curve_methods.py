"""Decompose every quadratic curve of the given records with both curves.Quadratic and curves.PlaneCurve, and compare
the normalized chirotopes of the components.

For every record whose matroid has components of quadratic curves, the systems are rebuilt in the frame of the record
as the classifier builds them (classify_low_dimension.low_systems, which also replaces semidefinite systems), and each
curve that Quadratic accepts is also decomposed by PlaneCurve.  The two lists of chirotopes, one entry per
component, are compared as multisets.  PlaneCurve may split a component that Quadratic joins, so the outcome is one
of: the same components; the same chirotopes with more components; the same chirotopes with other multiplicities; or
different chirotopes.
Usage: compare_curve_methods.py RECORDS_JSONL WORKERS OUT_JSONL
"""
import collections
import json
import multiprocessing
import sys
import time

from classify_low_dimension import low_systems
from curves import Piece, PlaneCurve, Quadratic, Undecided
from realization_spaces import Matroid, Space


def curves_of(record):
    """The pieces of the record's matroid, in its frame, that are quadratic curves in both free variables."""
    m = Matroid.from_row(record["row"])
    space = Space(Matroid(m.n, tuple(record.get("frame", m.frame)), m.nonbases))
    systems, _ = low_systems(space, collections.Counter()) if space.status == "ok" else ([], None)
    for s in systems or []:
        if s["dim"] != 1:
            continue
        piece = Piece(space, s)
        if piece.status != "ok" or len(piece.rem) != 1 or len(piece.free) != 2:
            continue
        if not set(piece.free) <= piece.rem[0].free_symbols:
            continue
        try:
            Quadratic(piece)
        except ValueError:
            continue
        yield piece


def compare(record):
    start = time.time()
    outcomes = []
    try:
        for piece in curves_of(record):
            quadratic = collections.Counter(Quadratic(piece).components())
            try:
                general = collections.Counter(PlaneCurve(piece).components())
            except Undecided as e:
                outcomes.append("different: undecided, " + str(e))
                continue
            if general == quadratic:
                outcomes.append("same components")
            elif set(general) == set(quadratic) and all(general[c] >= quadratic[c] for c in quadratic):
                outcomes.append("same chirotopes, more components")
            elif set(general) == set(quadratic):
                outcomes.append("same chirotopes, other multiplicities")
            else:
                outcomes.append("different chirotopes")
    except Exception as e:
        outcomes.append("different: error " + repr(e)[:120])
    return {"row": record["row"], "frame": record.get("frame"), "curves": outcomes, "seconds": round(time.time() - start, 1)}


def main():
    records = [json.loads(l) for l in open(sys.argv[1])]
    records = [r for r in records if r.get("kinds", {}).get("curve components")]
    stats = collections.Counter()
    with multiprocessing.Pool(int(sys.argv[2]), maxtasksperchild=20) as pool, open(sys.argv[3], "w") as out:
        for c in pool.imap_unordered(compare, records, chunksize=1):
            out.write(json.dumps(c) + "\n")
            out.flush()
            stats.update(c["curves"])
            stats["records"] += 1
            stats["records without a quadratic curve"] += not c["curves"]
    print(json.dumps(stats))


if __name__ == "__main__":
    main()

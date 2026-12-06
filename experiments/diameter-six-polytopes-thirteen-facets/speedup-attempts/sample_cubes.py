"""Hardness estimate by cube sampling (not used for certificates).

Splits the path CNF of one type on m sign variables chosen at random among the (d+1)-sets that
contain no path facet, and writes `samples` random cubes (the CNF plus m unit clauses). The sum
over all 2^m cubes of the solve time estimates the cost of the whole instance.

Usage: sample_cubes.py d n k "<path>" m samples seed outdir
"""
import itertools
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import encode_path


def main():
    d, n, k = map(int, sys.argv[1:4])
    path = encode_path.parse_path(sys.argv[4])
    m, samples, seed = map(int, sys.argv[5:8])
    outdir = Path(sys.argv[8])
    outdir.mkdir(parents=True, exist_ok=True)
    nvar, clauses = encode_path.build(d, n, k, path)
    bases = list(itertools.combinations(range(n), d + 1))
    facets = [set(F) for F in path]
    free = [i + 1 for i, B in enumerate(bases) if not any(F <= set(B) for F in facets)]
    rng = random.Random(seed)
    chosen = rng.sample(free, m)
    head = f"p cnf {nvar} {len(clauses) + m}\n"
    body = "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)
    for s in range(samples):
        signs = [rng.choice((1, -1)) for _ in range(m)]
        with open(outdir / f"cube{s}.cnf", "w") as f:
            f.write(head)
            f.write(body)
            for v, sg in zip(chosen, signs):
                f.write(f"{sg * v} 0\n")
    print(f"{len(free)} free sign variables; split on {chosen}")


if __name__ == "__main__":
    main()

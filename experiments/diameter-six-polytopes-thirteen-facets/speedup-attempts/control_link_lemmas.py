"""Soundness control for encode_link_lemmas.py on random real polytopes (exact rational arithmetic).

For each trial: random integer points, a farthest pair of disjoint facets, a geodesic between them;
the assignment the polytope gives (signs, facets, distances from P_0, link vertices) must satisfy
every clause. Also counts lemma clauses whose conclusion is the only true literal (the lemma bites).
Usage: control_link_lemmas.py trials_per_case
"""
import itertools
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import encode_link_lemmas
import verify_real_polytopes as vr

CASES = [(3, 8), (4, 8), (4, 9), (4, 10), (5, 10), (5, 11), (3, 10), (4, 11)]


def trial(d, n, rng):
    while True:
        points = [tuple(rng.randint(-60, 60) for _ in range(d)) for _ in range(n)]
        chi = vr.chirotope(points, d)
        if chi is None:
            continue
        facets = vr.facets_of(chi, d, n)
        pairs = [(A, B) for A in facets for B in facets if not set(A) & set(B)]
        if pairs:
            break
    far = {}
    for A, B in sorted(pairs):
        far.setdefault(vr.distances(facets, A, n)[0][B], []).append((A, B))
    A, B = rng.choice(far[max(far)])
    dist, prev = vr.distances(facets, A, n)
    path = [B]
    while prev[path[-1]] is not None:
        path.append(prev[path[-1]])
    path.reverse()
    k = len(path) - 1
    if k < 2:
        return None
    points, path = vr.canonical_points(points, path, d, n)
    chi = vr.oriented(vr.chirotope(points, d), path, n)
    facets = vr.facets_of(chi, d, n)
    dist, _ = vr.distances(facets, path[0], n)
    nvar, clauses, lv = encode_link_lemmas.build(d, n, k, path)
    values = vr.assignment(chi, facets, dist, d, n, k)
    for (sigma, w), v in lv.items():
        values[v] = any(set(sigma) | {w} <= set(F) for F in facets)
    for v in range(1, nvar + 1):
        values.setdefault(v, False)
    bad = vr.violated(clauses, values)
    base = len(encode_link_lemmas.encode_path.build(d, n, k, path)[1])
    tight = 0
    for c in clauses[base:]:
        true_lits = [l for l in c if (l > 0) == values[abs(l)]]
        if len(true_lits) == 1 and len(c) > 2:
            tight += 1
    return k, len(bad), tight


def main():
    per_case = int(sys.argv[1])
    rng = random.Random(20261206)
    failures = 0
    for d, n in CASES:
        results = [r for r in (trial(d, n, rng) for _ in range(per_case)) if r]
        bad = sum(r[1] for r in results)
        failures += bad > 0
        print(f"{'ok  ' if bad == 0 else 'FAIL'} d={d} n={n}: {len(results)} polytopes, distances "
              f"{sorted({r[0] for r in results})}, violated {bad}, tight lemma clauses "
              f"{sum(r[2] for r in results)}")
    print("all ok" if not failures else f"{failures} case(s) failed")


if __name__ == "__main__":
    main()

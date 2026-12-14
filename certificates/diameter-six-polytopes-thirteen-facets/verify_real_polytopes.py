"""Controls for the CNF on real simplicial polytopes, with exact rational determinants.

Positive control: for random integer point sets in general position in R^d, take two disjoint
facets as far apart as any disjoint pair, a shortest facet path between them, and relabel the points canonically. Then
  (a) the type of the path is among the types enumerate_paths.py lists for (d, n, k), and
  (b) the true chirotope, facet indicators and distances satisfy every clause of encode_path.py,
      in both encodings (base, and with the ridge clauses).
Negative controls on the same polytopes:
  (c) for a walk that is not a shortest path (a geodesic followed by a step out and back), the true
      assignment violates exactly one clause, the final one, which says the end facet is not
      reachable in fewer steps;
  (d) for a path whose second d-set is not a facet, the true assignment violates a clause;
  (e) random signs on the (d+1)-subsets, which are not a chirotope, violate a three-term
      Grassmann-Pluecker clause;
  (f) the true assignment with one facet marked as a non-facet violates a ridge clause (its
      neighbours across its ridges then have a ridge in no second facet).
"""
import itertools
import random
import sys
from collections import deque
from fractions import Fraction

import encode_path
import enumerate_paths

TRIALS = [(3, 8, 5), (4, 9, 4), (3, 10, 3), (4, 10, 2), (5, 10, 2)]
SEED = 20261206


def det(rows):
    m = [[Fraction(x) for x in row] for row in rows]
    size = len(m)
    sign = 1
    for c in range(size):
        p = next((r for r in range(c, size) if m[r][c] != 0), None)
        if p is None:
            return Fraction(0)
        if p != c:
            m[c], m[p] = m[p], m[c]
            sign = -sign
        for r in range(c + 1, size):
            f = m[r][c] / m[c][c]
            for cc in range(c, size):
                m[r][cc] -= f * m[c][cc]
    out = Fraction(sign)
    for c in range(size):
        out *= m[c][c]
    return out


def chirotope(points, d):
    chi = {}
    for B in itertools.combinations(range(len(points)), d + 1):
        v = det([[1] + list(points[i]) for i in B])
        if v == 0:
            return None
        chi[B] = 1 if v > 0 else -1
    return chi


def sign_of(chi, seq):
    inversions = sum(1 for i in range(len(seq)) for j in range(i + 1, len(seq)) if seq[i] > seq[j])
    return (-1 if inversions % 2 else 1) * chi[tuple(sorted(seq))]


def facets_of(chi, d, n):
    return {T for T in itertools.combinations(range(n), d)
            if len({sign_of(chi, T + (x,)) for x in range(n) if x not in T}) == 1}


def distances(facets, start, n):
    dist = {start: 0}
    prev = {start: None}
    queue = deque([start])
    while queue:
        T = queue.popleft()
        for a in T:
            for b in range(n):
                if b in T:
                    continue
                T2 = tuple(sorted((set(T) - {a}) | {b}))
                if T2 in facets and T2 not in dist:
                    dist[T2] = dist[T] + 1
                    prev[T2] = T
                    queue.append(T2)
    return dist, prev


def canonical_points(points, path, d, n):
    """Relabel so that the path is in canonical form; return new points and the relabelled path."""
    sets = [set(F) for F in path]
    label = {}
    old_count = new_count = 0
    for prev, cur in zip(sets, sets[1:]):
        gone = (prev - cur).pop()
        came = (cur - prev).pop()
        if gone in sets[0] and gone not in label:
            label[gone] = old_count
            old_count += 1
        if came not in sets[0] and came not in label:
            label[came] = d + new_count
            new_count += 1
    for x in range(n):
        if x not in label:
            label[x] = len(label)
    inverse = {v: x for x, v in label.items()}
    new_points = [points[inverse[i]] for i in range(n)]
    new_path = [tuple(sorted(label[x] for x in F)) for F in path]
    return new_points, new_path


def assignment(chi, facets, dist, d, n, k):
    values = {}
    var = 0
    for B in itertools.combinations(range(n), d + 1):
        var += 1
        values[var] = chi[B] > 0
    dsets = list(itertools.combinations(range(n), d))
    for T in dsets:
        var += 1
        values[var] = T in facets
    for j in range(k):
        for T in dsets:
            var += 1
            values[var] = T in dist and dist[T] <= j
    return values


def violated(clauses, values):
    return [c for c in clauses if not any((lit > 0) == values[abs(lit)] for lit in c)]


def oriented(chi, path, n):
    """Flip all signs if needed so that the first facet has the other points on its positive side."""
    P0 = path[0]
    x0 = next(x for x in range(n) if x not in P0)
    if sign_of(chi, P0 + (x0,)) < 0:
        return {B: -s for B, s in chi.items()}
    return chi


def run_trial(d, n, rng, type_cache):
    while True:
        points = [tuple(rng.randint(-50, 50) for _ in range(d)) for _ in range(n)]
        chi = chirotope(points, d)
        if chi is None:
            continue
        facets = facets_of(chi, d, n)
        pairs = [(A, B) for A in facets for B in facets if not set(A) & set(B)]
        if pairs:
            break
    far = {}
    for A, B in sorted(pairs):
        far.setdefault(distances(facets, A, n)[0][B], []).append((A, B))
    A, B = rng.choice(far[max(far)])
    dist, prev = distances(facets, A, n)
    path = [B]
    while prev[path[-1]] is not None:
        path.append(prev[path[-1]])
    path.reverse()
    k = len(path) - 1
    points, path = canonical_points(points, path, d, n)
    chi = oriented(chirotope(points, d), path, n)
    facets = facets_of(chi, d, n)
    dist, _ = distances(facets, path[0], n)
    if (d, n, k) not in type_cache:
        type_cache[d, n, k] = enumerate_paths.enumerate_types(d, n, k)
    rev = enumerate_paths.canonical([frozenset(F) for F in path[::-1]], d)
    listed = min(tuple(path), rev) in type_cache[d, n, k]
    _, clauses = encode_path.build(d, n, k, path)
    values = assignment(chi, facets, dist, d, n, k)
    _, ridge_clauses = encode_path.build(d, n, k, path, ridges=True)
    bad_true = violated(clauses, values) + violated(ridge_clauses, values)
    # (f) one facet off the path marked as a non-facet
    hidden = next(T for T in sorted(facets) if T not in path)
    fac_var = len(list(itertools.combinations(range(n), d + 1))) + 1 + sorted(
        itertools.combinations(range(n), d)).index(hidden)
    hidden_values = dict(values)
    hidden_values[fac_var] = False
    hidden_caught = bool(violated(ridge_clauses[len(clauses):], hidden_values))
    # (c) a walk that is not a shortest path
    last = path[-1]
    step_out = next(T for T in sorted(facets) if len(set(T) & set(last)) == d - 1 and T != path[-2])
    walk = path + [step_out, last]
    _, walk_clauses = encode_path.build(d, n, k + 2, walk)
    bad_walk = violated(walk_clauses, assignment(chi, facets, dist, d, n, k + 2))
    shortcut_caught = bad_walk == [walk_clauses[-1]]
    # (d) a non-facet d-set in the path
    non_facet = next((T for T in itertools.combinations(range(n), d)
                      if T not in facets and len(set(T) & set(path[0])) == d - 1), None)
    if non_facet is None:
        non_facet_caught = True
    else:
        bad_path = [path[0], non_facet] + path[2:]
        _, bad_clauses = encode_path.build(d, n, k, bad_path)
        non_facet_caught = bool(violated(bad_clauses, assignment(chi, facets, dist, d, n, k)))
    # (e) random signs
    noise = {B: rng.choice((-1, 1)) for B in chi}
    noise = oriented(noise, path, n)
    gp_count = 16 * len(list(itertools.combinations(range(n), d - 1))) * len(
        list(itertools.combinations(range(n - d + 1), 4)))
    noise_values = assignment(noise, facets_of(noise, d, n), dist, d, n, k)
    noise_caught = bool(violated(clauses[:gp_count], noise_values))
    ok = (listed and not bad_true and shortcut_caught and non_facet_caught and noise_caught
          and hidden_caught)
    print(f"{'ok  ' if ok else 'FAIL'} d={d} n={n}: distance {k}, type listed {listed}, "
          f"violated by true assignment {len(bad_true)}, shortcut caught {shortcut_caught}, "
          f"non-facet caught {non_facet_caught}, random signs caught {noise_caught}, "
          f"hidden facet caught {hidden_caught}")
    return ok


def main():
    rng = random.Random(SEED)
    cache = {}
    failures = 0
    for d, n, trials in TRIALS:
        for _ in range(trials):
            failures += not run_trial(d, n, rng, cache)
    print("all checks passed" if not failures else f"{failures} trial(s) failed")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())

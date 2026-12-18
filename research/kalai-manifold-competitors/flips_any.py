"""Random bistellar-flip walks on closed combinatorial d-manifolds (d = 2 or 3)
followed by a facet-ridge-graph competitor search (manifold-only cuts).
Reports competitors K with sphere links that are non-isomorphic to S."""
import sys, os, random, itertools, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import defaultdict
from cx import parse_lutz, relabel, dreadnaut_canon
from recon2 import run, fvec


def faces(F, k):
    s = defaultdict(list)
    for f in F:
        for c in itertools.combinations(f, k):
            s[c].append(f)
    return s


def bistellar(F, rng, nextv, d, grow):
    """One random bistellar move on a d-manifold given as set of sorted tuples.
    A move replaces star(A) = A * dB by B * dA where |A|+|B| = d+2, A a face
    with link(A) = boundary of simplex B and B not a face."""
    F = set(F)
    # choose |A| = i (1..d+1); i = d+1 means subdivide facet (B = new vertex)
    weights = [1] * (d + 1)
    if grow:
        weights[-1] = 3  # subdivisions
    else:
        weights[0] = 3   # vertex removals
    i = rng.choices(range(1, d + 2), weights)[0]
    if i == d + 1:
        f = rng.choice(list(F))
        v = nextv
        F.remove(f)
        for t in itertools.combinations(f, d):
            F.add(tuple(sorted(t + (v,))))
        return F, nextv + 1
    FA = faces(F, i)
    A = rng.choice(list(FA))
    star = FA[A]
    if len(star) != d + 2 - i:
        return None
    B = set().union(*map(set, star)) - set(A)
    if len(B) != d + 2 - i:
        return None
    B = tuple(sorted(B))
    if len(B) >= 1 and B in faces(F, len(B)):
        return None
    new = []
    for t in itertools.combinations(A, len(A) - 1):
        new.append(tuple(sorted(t + B)))
    F -= set(star)
    for f in new:
        if f in F:
            return None
        F.add(f)
    return F, nextv


def main():
    seed_file, name_sel, seed, nsamples, lo, hi, gap = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
    rng = random.Random(seed)
    lst = parse_lutz(seed_file)
    (name, F0), = [x for x in lst if x[0] == name_sel]
    F0, nv = relabel(F0)
    d = len(F0[0]) - 1
    F, nextv = set(F0), nv
    seen = set()
    t0 = time.time()
    k = 0
    while k < nsamples:
        moved = 0
        while moved < gap:
            grow = len(F) < (lo + hi) // 2
            r = bistellar(F, rng, nextv, d, grow if lo <= len(F) <= hi else len(F) < lo)
            if r is not None:
                F, nextv = r
                moved += 1
        k += 1
        FF, n = relabel(sorted(F))
        h = dreadnaut_canon(FF, n)
        if h in seen:
            continue
        seen.add(h)
        sols = run(FF, verbose=False, manifold_only=True, maxsol=20)
        non = [s for s in sols if not s['iso']]
        man = [s for s in non if s['links_ok']]
        tag = 'MANIFOLD-COMPETITOR' if man else ('other' if non else 'unique')
        print(f"{name} seed={seed} k={k} f={fvec(FF)} sols={len(sols)} non={len(non)} {tag} t={time.time()-t0:.0f}s", flush=True)
        if man:
            print('S=', json.dumps(FF), flush=True)
            for s in man:
                print('K=', s['fvec'], json.dumps(s['facets']), flush=True)


if __name__ == '__main__':
    main()

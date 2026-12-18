"""Random bistellar-flip walk on 3-spheres that never deletes an original edge
(so a knotted 3-edge cycle of the seed survives; every sample is then a
non-constructible PL 3-sphere by Hachimori-Ziegler).  Each sample is tested
with recon.run for a non-isomorphic complex with the same facet-ridge graph."""
import sys, os, random, itertools, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import defaultdict
from cx import parse_lutz, relabel, dreadnaut_canon, fvector
from recon2 import run


def faces(F, k):
    s = defaultdict(list)
    for f in F:
        for c in itertools.combinations(f, k):
            s[c].append(f)
    return s


def step(F, orig_edges, orig_verts, nextv, rng, lo, hi):
    F = set(F)
    m = len(F)
    moves = ['23', '32', '14', '41']
    w = [3, 3, 1, 1]
    if m < lo:
        w = [4, 1, 2, 0]
    elif m > hi:
        w = [1, 4, 0, 2]
    mv = rng.choices(moves, w)[0]
    E = faces(F, 2)
    if mv == '23':
        T = faces(F, 3)
        t = rng.choice(list(T))
        f1, f2 = T[t]
        d = (set(f1) - set(t)).pop(); e = (set(f2) - set(t)).pop()
        if tuple(sorted((d, e))) in E:
            return None
        a, b, c = t
        F -= {f1, f2}
        for x, y in ((a, b), (a, c), (b, c)):
            F.add(tuple(sorted((x, y, d, e))))
        return F, nextv
    if mv == '32':
        cand = [e for e, fs in E.items() if len(fs) == 3 and e not in orig_edges]
        if not cand:
            return None
        de = rng.choice(cand)
        fs = E[de]
        abc = tuple(sorted(set().union(*map(set, fs)) - set(de)))
        if len(abc) != 3:
            return None
        if abc in faces(F, 3):
            return None
        F -= set(fs)
        F.add(tuple(sorted(abc + (de[0],))))
        F.add(tuple(sorted(abc + (de[1],))))
        return F, nextv
    if mv == '14':
        f = rng.choice(list(F))
        v = nextv
        F.remove(f)
        for t in itertools.combinations(f, 3):
            F.add(tuple(sorted(t + (v,))))
        return F, nextv + 1
    if mv == '41':
        V = faces(F, 1)
        cand = [v for (v,), fs in V.items() if len(fs) == 4 and v not in orig_verts]
        if not cand:
            return None
        v = rng.choice(cand)
        fs = V[(v,)]
        abcd = tuple(sorted(set().union(*map(set, fs)) - {v}))
        if len(abcd) != 4 or abcd in F:
            return None
        F -= set(fs)
        F.add(abcd)
        return F, nextv
    return None


def main():
    seed_file, seed, nsamples, lo, hi, gap = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    rng = random.Random(seed)
    (name, F0), = parse_lutz(seed_file)
    F0, nv = relabel(F0)
    orig_edges = set(faces(F0, 2))
    orig_verts = set(range(nv))
    F = set(F0)
    nextv = nv
    seen = set()
    t0 = time.time()
    for k in range(nsamples):
        moved = 0
        while moved < gap:
            r = step(F, orig_edges, orig_verts, nextv, rng, lo, hi)
            if r is not None:
                F, nextv = r
                moved += 1
        FF, n = relabel(sorted(F))
        h = dreadnaut_canon(FF, n)
        if h in seen:
            continue
        seen.add(h)
        sols = run(FF, verbose=False, manifold_only=True)
        non = [s for s in sols if not s['iso']]
        man = [s for s in non if s['links_ok']]
        tag = 'MANIFOLD-COMPETITOR' if man else ('singular' if non else 'unique')
        print(f"{name} seed={seed} k={k} f={fvector(FF)} sols={len(sols)} {tag} t={time.time()-t0:.0f}s", flush=True)
        if man:
            print('S=', json.dumps(FF), flush=True)
            for s in man:
                print('K=', json.dumps(s) if isinstance(s, tuple) else json.dumps(s['facets']), flush=True)


if __name__ == '__main__':
    main()

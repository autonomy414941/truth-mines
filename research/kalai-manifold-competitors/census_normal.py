"""Competitors of 3-spheres whose vertex links are connected (vertex-normal), with link data."""
import os, sys, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import defaultdict
from cx import parse_lutz
from recon2 import run
from multiprocessing import Pool
def linkdata(F):
    V = sorted({x for f in F for x in f})
    chis = []
    for v in V:
        L = [tuple(sorted(set(f) - {v})) for f in F if v in f]
        lv = {x for t in L for x in t}; le = {e for t in L for e in itertools.combinations(t, 2)}
        chis.append(len(lv) - len(le) + len(L))
    E = {e for f in F for e in itertools.combinations(sorted(f), 2)}
    bad_edges = 0
    for e in E:
        L = [tuple(sorted(set(f) - set(e))) for f in F if set(e) <= set(f)]
        adj = defaultdict(set)
        for a, b in L: adj[a].add(b); adj[b].add(a)
        s = next(iter(adj)); seen = {s}; st = [s]
        while st:
            a = st.pop()
            for b in adj[a]:
                if b not in seen: seen.add(b); st.append(b)
        if len(seen) != len(adj): bad_edges += 1
    return sorted(chis), bad_edges
def load(path, typ):
    lst = parse_lutz(path); types = {}
    for line in open(typ):
        if ':' in line:
            a, b = line.split(':', 1); types[a.strip()] = b.strip()
    return [x for x in lst if types.get(x[0]) == 'S^3']
def work(item):
    name, facets = item
    sols = run(facets, manifold_only=True, maxsol=20)
    out = []
    for s in sols:
        if s['iso']: continue
        chis, be = linkdata(s['facets'])
        out.append((s['fvec'], s['links_ok'], chis, be))
    return name, len(facets), out
if __name__ == '__main__':
    lst = load(sys.argv[1], sys.argv[2])
    print('spheres', len(lst), flush=True)
    t0 = time.time(); cnt = hit = 0
    with Pool(int(sys.argv[3])) as p:
        for name, m, out in p.imap_unordered(work, lst, chunksize=2):
            cnt += 1
            if out:
                hit += 1; print('COMP', name, m, out, flush=True)
            if cnt % 5000 == 0: print('progress', cnt, 'with vertex-normal competitors', hit, f'{time.time()-t0:.0f}s', flush=True)
    print('total', cnt, 'with vertex-normal competitors', hit, f'{time.time()-t0:.0f}s', flush=True)

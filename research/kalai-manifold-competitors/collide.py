import os, sys, subprocess, re, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cx import parse_lutz, relabel, dual_graph, dreadnaut_canon
from multiprocessing import Pool
from collections import defaultdict
def gcanon(F):
    nb = dual_graph(F)
    m = len(F)
    s = [f"n={m} g"] + [f"{u}: " + ' '.join(str(v) for v, _ in nb[u]) + ';' for u in range(m)]
    s[-1] = s[-1][:-1] + '.'
    s.append("c -a -m x z q")
    out = subprocess.run(['dreadnaut'], input='\n'.join(s) + '\n', capture_output=True, text=True).stdout
    return re.findall(r'\[(\S+ \S+ \S+)\]', out)[-1]
def work(item):
    name, F = item
    Fr, n = relabel(F)
    return name, n, len(Fr), gcanon(Fr), dreadnaut_canon(Fr, n)
if __name__ == '__main__':
    items = []
    for p in sys.argv[2:]:
        items += parse_lutz(p)
    print('items', len(items), flush=True)
    t0 = time.time()
    groups = defaultdict(list)
    with Pool(int(sys.argv[1])) as pool:
        for k, (name, n, m, g, c) in enumerate(pool.imap_unordered(work, items, chunksize=64)):
            groups[(m, g)].append((name, n, c))
            if (k + 1) % 50000 == 0:
                print('progress', k + 1, f'{time.time()-t0:.0f}s', flush=True)
    coll = 0
    for key, L in groups.items():
        cs = {c for _, _, c in L}
        if len(cs) > 1:
            coll += 1
            print('COLLISION', key, L, flush=True)
    dup = sum(1 for L in groups.values() if len(L) > 1)
    print('graphs', len(groups), 'groups with >1 complex', dup, 'non-isomorphic collisions', coll, f'{time.time()-t0:.0f}s', flush=True)

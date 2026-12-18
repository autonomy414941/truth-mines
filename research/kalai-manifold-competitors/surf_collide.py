import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from surfparse import parse_lex, parse_types
from collide import gcanon
from cx import relabel, dreadnaut_canon
from multiprocessing import Pool
from collections import defaultdict
def work(item):
    name, F = item
    Fr, n = relabel(F)
    return name, n, len(Fr), gcanon(Fr), dreadnaut_canon(Fr, n)
if __name__ == '__main__':
    items = parse_lex(sys.argv[2]); types = parse_types(sys.argv[3])
    print('items', len(items), 'types', len(types), flush=True)
    t0 = time.time()
    groups = defaultdict(list)
    with Pool(int(sys.argv[1])) as pool:
        for name, n, m, g, c in pool.imap_unordered(work, items, chunksize=64):
            groups[(m, g)].append((name, n, c, types.get(name)))
    coll = 0; cross = 0
    for key, L in groups.items():
        cs = {c for _, _, c, _ in L}
        if len(cs) > 1:
            coll += 1
            ts = {t for _, _, _, t in L}
            if len(ts) > 1: cross += 1
            print('COLLISION', key[0], 'CROSS' if len(ts) > 1 else '', [(a, b, t) for a, b, _, t in L], flush=True)
    print('graphs', len(groups), 'noniso collisions', coll, 'cross-type', cross, f'{time.time()-t0:.0f}s', flush=True)

import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cx import parse_lutz, relabel
from cand_peripheral import candidates
from multiprocessing import Pool
def work(item):
    name, F = item
    Fr, n = relabel(F)
    t = time.time()
    ex = candidates(Fr, maxextra=5)
    return name, n, len(Fr), len(Fr[0]) - 1, len(ex), [len(h) for h in ex], time.time() - t
if __name__ == '__main__':
    items = []
    for p in sys.argv[2:]:
        items += parse_lutz(p)
    bad = 0
    with Pool(int(sys.argv[1])) as pool:
        for name, n, m, d, k, sz, dt in pool.imap_unordered(work, items):
            if k: bad += 1; print('EXTRA', name, 'n', n, 'facets', m, 'd', d, sz, flush=True)
    print('done', len(items), 'with extra peripheral', bad, flush=True)

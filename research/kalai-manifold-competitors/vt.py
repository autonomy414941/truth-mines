import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cx import parse_lutz, relabel
from recon2 import run
from multiprocessing import Pool
def load(path, typ, want):
    lst = parse_lutz(path)
    types = {}
    if typ:
        for line in open(typ, encoding='latin-1'):
            if ':' in line:
                a, b = line.split(':', 1); types[a.strip()] = b.strip()
    return [(n, f, types.get(n, '?')) for n, f in lst if (want is None or types.get(n) == want)]
def work(item):
    name, facets, ty = item
    t = time.time()
    try:
        sols = run(facets, manifold_only=True, maxsol=50)
    except Exception as e:
        return name, ty, len(facets), -1, str(e)[:80], time.time() - t
    non = [s for s in sols if not s['iso']]
    return name, ty, len(facets), len(sols), [(s['fvec'], s['links_ok']) for s in non], time.time() - t
if __name__ == '__main__':
    items = []
    args = sys.argv[1:]
    nproc = int(args.pop(0))
    while args:
        p, t, w = args[:3]; args = args[3:]
        items += load(p, None if t == '-' else t, None if w == '-' else w)
    items.sort(key=lambda x: len(x[1]))
    print('items', len(items), 'max facets', len(items[-1][1]), flush=True)
    with Pool(nproc) as pool:
        for r in pool.imap_unordered(work, items):
            name, ty, m, ns, non, dt = r
            flag = 'NONISO' if (ns and non) else ''
            print(name, ty, m, 'extra', ns, non, f'{dt:.1f}s', flag, flush=True)
    print('done', flush=True)

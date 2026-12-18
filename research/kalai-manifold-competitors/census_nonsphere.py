import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cx import parse_lutz
from recon2 import run
from multiprocessing import Pool
def load(path, typ):
    lst = parse_lutz(path)
    types = {}
    for line in open(typ):
        if ':' in line:
            a, b = line.split(':', 1); types[a.strip()] = b.strip()
    return [(x[0], x[1], types.get(x[0])) for x in lst if types.get(x[0]) != 'S^3']
def work(item):
    name, facets, ty = item
    sols = run(facets, manifold_only=True)
    non = [s for s in sols if not s['iso']]
    man = [s for s in non if s['links_ok']]
    return name, ty, len(facets), len(sols), len(non), man
if __name__ == '__main__':
    lst = []
    for a, b in [(sys.argv[1], sys.argv[2]), (sys.argv[3], sys.argv[4])]:
        lst += load(a, b)
    print('manifolds', len(lst), flush=True)
    with Pool(3) as p:
        for name, ty, m, ns, nn, man in p.imap_unordered(work, lst, chunksize=4):
            if ns:
                print(name, ty, m, 'extra', ns, 'noniso', nn, 'manifold-noniso', len(man), [s['fvec'] for s in man][:3], flush=True)
    print('done', flush=True)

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
    return [x for x in lst if types.get(x[0]) == 'S^3']
def work(item):
    name, facets = item
    sols = run(facets)
    non = [s for s in sols if not s['iso']]
    man = [s for s in non if s['links_ok']]
    return name, len(facets), len(sols), len(non), man
if __name__ == '__main__':
    lst = load(sys.argv[1], sys.argv[2])
    lo, hi = int(sys.argv[4]), int(sys.argv[5])
    lst = lst[lo:hi]
    print('spheres', len(lst), flush=True)
    t0 = time.time()
    cnt = sing = manc = 0; extra = 0
    with Pool(int(sys.argv[3])) as p:
        for name, m, ns, nn, man in p.imap_unordered(work, lst, chunksize=8):
            cnt += 1; extra += (ns > 0)
            if nn: sing += 1
            if man:
                manc += 1
                print('MANIFOLD-COMPETITOR', name, m, [s['facets'] for s in man], flush=True)
            if cnt % 5000 == 0:
                print('progress', cnt, 'with-extra', extra, 'noniso', sing, 'manifold-noniso', manc, f'{time.time()-t0:.0f}s', flush=True)
    print('total', cnt, 'with-extra', extra, 'noniso', sing, 'manifold-noniso', manc, f'{time.time()-t0:.0f}s', flush=True)

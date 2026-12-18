import os, sys, time, multiprocessing as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cx import parse_lutz, relabel
from recon2 import run, fvec
def one(path, q):
    try:
        items = parse_lutz(path)
        out = []
        for name, F in items:
            t = time.time()
            Fr, n = relabel(F)
            res = run(Fr, maxsol=5, manifold_only=True)
            out.append((name, fvec(Fr), res, time.time() - t))
        q.put(out)
    except Exception as e:
        q.put([('ERR', str(e)[:200])])
if __name__ == '__main__':
    tl = float(sys.argv[1])
    for path in sys.argv[2:]:
        q = mp.Queue(); p = mp.Process(target=one, args=(path, q)); p.start(); p.join(tl)
        if p.is_alive():
            p.terminate(); print(path.split('/')[-1], 'TIMEOUT', flush=True); continue
        r = q.get() if not q.empty() else 'none'
        for item in r:
            if item[0] == 'ERR': print(path.split('/')[-1], 'ERROR', item[1], flush=True); continue
            name, fv, res, dt = item
            print(path.split('/')[-1], name, fv, 'extra', len(res), [(s['iso'], s['links_ok'], s['fvec']) for s in res], f'{dt:.1f}s', flush=True)

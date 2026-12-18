import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cx import parse_lutz, relabel
from recon2 import run, fvec
(name, F), = parse_lutz(sys.argv[1])
F, n = relabel(F)
reps = int(sys.argv[2]) if len(sys.argv) > 2 else 1
for r in range(reps):
    a, b = n, n + 1
    F = [tuple(sorted(f + (a,))) for f in F] + [tuple(sorted(f + (b,))) for f in F]
    n += 2
    t = time.time()
    sols = run(F, verbose=True, manifold_only=True)
    print('suspension', r + 1, 'fvec', fvec(F), 'extra', len(sols), [(s['fvec'], s['iso'], s['links_ok']) for s in sols], f'{time.time()-t:.1f}s', flush=True)

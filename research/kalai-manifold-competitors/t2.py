import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cx import parse_lutz
from recon2 import run
for path in sys.argv[1:]:
    for name, F in parse_lutz(path):
        t=time.time()
        sols = run(F, verbose=True)
        print(name, 'extra', len(sols), [ (s['fvec'], s['iso'], s['links_ok']) for s in sols], f'{time.time()-t:.1f}s', flush=True)

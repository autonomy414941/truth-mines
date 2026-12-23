# Error of the kap=0 solution at t = 1/d and t = 2/d for kap = c d^p: which power p keeps it bounded?
import numpy as np, sys, io, contextlib, re
from modulated_layer import run
from concurrent.futures import ProcessPoolExecutor
def one(a):
    d, kap = a; b = io.StringIO()
    with contextlib.redirect_stdout(b): run(d, kap, 0.5, 0.0, nz=32, ny=48)
    r = [float(x) for x in re.findall(r"t=\s*[\d.]+\s+(\S+)", b.getvalue())]
    return d, kap, r[2] if len(r) > 2 else np.nan, r[-1]
if __name__ == "__main__":
    jobs = [(d, c*d**2) for d in (0.08, 0.04, 0.02) for c in (0.1, 0.01, 0.001)]
    with ProcessPoolExecutor(2) as ex:
        for d, k, e1, e2 in ex.map(one, jobs):
            print(f"d={d:<5} kap={k:.2e} (kap/d^2={k/d**2:g})  error at 1/d: {e1:.2e}  at 2/d: {e2:.2e}   error/kap*d^2 at 2/d: {e2/k*d**2:.3g}  error/kap*d^3: {e2/k*d**3:.3g}", flush=True)

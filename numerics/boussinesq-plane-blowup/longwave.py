# Growth of long waves along the layer, kappa = c d^2 (uses growth.py).
import numpy as np
from growth import layer
from multiprocessing import Pool
ds = [0.08, 0.04, 0.02, 0.01, 0.005]; cs = [0.01, 0.1, 1.0, 10.0]
if __name__ == "__main__":
    with Pool(2) as p: out = p.map(layer, [(d, c*d*d) for d in ds for c in cs][::-1], chunksize=1)
    r = {(d, round(k/d/d, 4)): v for d, k, v in out}
    print("log of max growth, kappa = c d^2"); print("     d  " + "".join(f"  c={c:<6g}" for c in cs) + "  log(1/d)")
    for d in ds: print(f"{d:7.3f} " + "".join(f"{r[d,c]:10.3f}" for c in cs) + f"  {np.log(1/d):8.3f}")
    for c in cs:
        v = [r[d,c] for d in ds]; print(f"c={c:<5g} exponent p in d^-p, between successive d:", [round((v[i+1]-v[i])/np.log(2), 2) for i in range(len(ds)-1)])

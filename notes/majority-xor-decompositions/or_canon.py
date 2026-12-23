# Exhaustive search for (d,D) pairs with isomorph rejection under coordinate permutations at intermediate sizes.
import sys, time, itertools, numpy as np
from or_ext import extend
def canon(sols, k):
    N = 1 << k
    arr = np.array(sols, dtype=np.uint64)
    bits = ((arr[:, None] >> np.arange(N, dtype=np.uint64)) & np.uint64(1)).astype(np.uint8)
    pad = (-N) % 64
    best = None
    for perm in itertools.permutations(range(k)):
        idx = np.zeros(N, dtype=np.int64)
        for v in range(N):
            w = 0
            for i in range(k):
                if v >> i & 1: w |= 1 << perm[i]
            idx[v] = w
        g = bits[:, idx]
        if pad: g = np.concatenate([g, np.zeros((g.shape[0], pad), dtype=np.uint8)], axis=1)
        val = np.ascontiguousarray(np.packbits(g, axis=1, bitorder='little')).view('<u8')[:, 0]
        best = val if best is None else np.minimum(best, val)
    return [int(t) for t in np.unique(best)]
def run(d, D, kmax, kcanon):
    sols = [0]
    for k in range(1, kmax + 1):
        t = time.time()
        sols, nodes = extend(sols, k, d, D)
        msg = f"(d,D)=({d},{D}) k={k}: {len(sols)} extensions, {nodes} nodes, {time.time()-t:.1f}s"
        if sols and 2 <= k <= kcanon:
            t = time.time(); sols = canon(sols, k); msg += f"; {len(sols)} classes ({time.time()-t:.1f}s)"
        print(msg, flush=True)
        if not sols: break
    return sols
if __name__ == '__main__':
    d, D, kmax, kcanon = (int(t) for t in sys.argv[1:5])
    run(d, D, kmax, kcanon)

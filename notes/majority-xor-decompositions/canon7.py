import sys, itertools, numpy as np
k = 7; N = 128
rows = [l.split() for l in open(sys.argv[1]) if l.strip()]
vals = [(int(h, 16) << 64) | int(l, 16) for h, l in rows]
bits = np.array([[(v >> i) & 1 for i in range(N)] for v in vals], dtype=np.uint8)
best = None
for perm in itertools.permutations(range(k)):
    idx = np.zeros(N, dtype=np.int64)
    for v in range(N):
        w = 0
        for i in range(k):
            if v >> i & 1: w |= 1 << perm[i]
        idx[v] = w
    g = np.ascontiguousarray(np.packbits(bits[:, idx], axis=1, bitorder='little')).view('<u8')
    key = [tuple(r) for r in g.tolist()]
    best = key if best is None else [min(a, b) for a, b in zip(best, key)]
print("solutions", len(vals), "classes", len(set(best)))

# Test natural weight-function families across formats for saturation of the leading-monomial semigroup in(R).
import itertools, sys, time, random, pickle, os
import numpy as np
from hwv import *
from orders_scan import precompute, in_R, evaluate
from cone import indecomposables

fams = {
 'par_even':  lambda i, j, k: 1 if (i + j + k) % 2 == 0 else 0,
 'par_odd':   lambda i, j, k: 1 if (i + j + k) % 2 == 1 else 0,
 'sum_sq':    lambda i, j, k: (i + j + k) ** 2,
 '-sum_sq':   lambda i, j, k: -(i + j + k) ** 2,
 'prod':      lambda i, j, k: i * j * k,
 '-prod':     lambda i, j, k: -i * j * k,
 'pairs':     lambda i, j, k: i * j + j * k + i * k,
 '-pairs':    lambda i, j, k: -(i * j + j * k + i * k),
 'sq':        lambda i, j, k: i * i + j * j + k * k,
 '-sq':       lambda i, j, k: -(i * i + j * j + k * k),
 'lex+++':    lambda i, j, k: 10000 * i + 100 * j + k,
 'lex---':    lambda i, j, k: -(10000 * i + 100 * j + k),
 'tridiag':   lambda i, j, k: i * j + 100 * i * k + 10000 * j * k,
 '-tridiag':  lambda i, j, k: -(i * j + 100 * i * k + 10000 * j * k),
 'mod3_0':    lambda i, j, k: 1 if (i + j + k) % 3 == 0 else 0,
 'mod3_1':    lambda i, j, k: 1 if (i + j + k) % 3 == 1 else 0,
 'mod3_2':    lambda i, j, k: 1 if (i + j + k) % 3 == 2 else 0,
 'ij-k':      lambda i, j, k: -(i + j - k) ** 2,
 'antidiag2': lambda i, j, k: -((i - j) ** 2 + (j - k) ** 2 + (i - k) ** 2),
 'diag2':     lambda i, j, k: ((i - j) ** 2 + (j - k) ** 2 + (i - k) ** 2),
 'xor':       lambda i, j, k: ((i - 1) ^ (j - 1) ^ (k - 1)),
 '-xor':      lambda i, j, k: -((i - 1) ^ (j - 1) ^ (k - 1)),
}
if __name__ == "__main__":
    formats = [((2, 2, 2), 8), ((2, 2, 3), 8), ((2, 2, 4), 7), ((2, 3, 3), 6)]
    if len(sys.argv) > 1:
        formats = [(tuple(int(x) for x in f.split('x')), int(n)) for f, n in (arg.split(':') for arg in sys.argv[1:])]
    for dims, N in formats:
        t0 = time.time()
        data = precompute(dims, N)
        a, b, c = dims
        cells = [(i, j, k) for i in range(a) for j in range(b) for k in range(c)]
        print("format %s N=%d (precompute %.1fs, total HWV %d)" % (dims, N, time.time() - t0, sum(v[1].shape[0] for v in data.values())), flush=True)
        for name, F in fams.items():
            outs = []
            for seed in range(3):
                random.seed(seed)
                tb = tuple(random.random() for _ in cells)
                omega = tuple(F(i + 1, j + 1, k + 1) for (i, j, k) in cells)
                S = in_R(data, omega, tb)
                sup, viol = evaluate(S, N)
                gens = indecomposables(S, N)
                outs.append((viol, sup, len(gens), max(sum(g) for g in gens)))
            print("   %-10s (viol, support, #gens, maxdeg) per tiebreak: %s" % (name, outs), flush=True)

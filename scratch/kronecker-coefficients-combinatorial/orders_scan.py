# Scan weight orders: compute the leading-monomial semigroup in(R) of HW vectors up to degree N, report support and
# saturation violations (T not in in(R) but 2T in in(R)).
import itertools, sys, time, random, pickle, os
import numpy as np
from hwv import *

def precompute(dims, N):
    fn = 'hw_%dx%dx%d_%d.pkl' % (dims + (N,))
    if os.path.exists(fn):
        return pickle.load(open(fn, 'rb'))
    data = {}
    for n in range(1, N + 1):
        for margs in dominant_weights(dims, n):
            cells, tabs, basis = hw_space(dims, margs)
            if basis.shape[0] > 0:
                data[(n, margs)] = (tabs, basis)
    pickle.dump(data, open(fn, 'wb'))
    return data

def in_R(data, omega, tiebreak):
    S = {}
    for (n, margs), (tabs, basis) in data.items():
        S.setdefault(n, set()).update(leading_monomials(tabs, basis, omega, tiebreak))
    return S

def evaluate(S, N):
    support = set()
    for n in S:
        for t in S[n]:
            for idx, x in enumerate(t):
                if x: support.add(idx)
    viol = 0
    for n in range(2, N + 1, 2):
        for t in S.get(n, ()):
            if all(x % 2 == 0 for x in t):
                h = tuple(x // 2 for x in t)
                if h not in S.get(n // 2, set()):
                    viol += 1
    return len(support), viol

if __name__ == "__main__":
    dims = tuple(int(x) for x in sys.argv[1].split('x'))
    N = int(sys.argv[2])
    mode = sys.argv[3]
    data = precompute(dims, N)
    a, b, c = dims
    cells = [(i, j, k) for i in range(a) for j in range(b) for k in range(c)]
    random.seed(1)
    results = []
    if mode == 'binary':
        pats = list(itertools.product((0, 1), repeat=len(cells)))
    else:
        pats = [tuple(random.randint(0, 5) for _ in cells) for _ in range(int(mode))]
    t0 = time.time()
    for pat in pats:
        tb = tuple(random.random() for _ in cells)
        S = in_R(data, pat, tb)
        sup, viol = evaluate(S, N)
        results.append((viol, sup, pat, tb))
    results.sort()
    print("scanned %d orders in %.1fs" % (len(pats), time.time() - t0))
    from collections import Counter
    print("distribution (violations, support):", sorted(Counter((r[0], r[1]) for r in results).items())[:40])
    for r in results[:12]:
        print(r[0], r[1], dict((cells[i], r[2][i]) for i in range(len(cells)) if r[2][i]))
    pickle.dump(results, open('scan_%dx%dx%d_%s.pkl' % (dims + (mode,)), 'wb'))

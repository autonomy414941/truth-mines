# Test the conjectural description of the support of A0 (two layers):
#  (a) margins are partitions; (b) all partial column sums and partial row sums are partitions, and each new column
#  (row) adds at most two cells per column of the diagram (two-row admissibility); (c) shell sums
#  H_k = sum_{max(i,j)=k} m_ij are weakly decreasing.
import sys, pickle, itertools, re
from kron import partitions

def contingency(rows, cols):
    """all nonneg integer matrices with given row and column sums"""
    a, b = len(rows), len(cols)
    def rec(i, colrem):
        if i == a:
            if all(c == 0 for c in colrem): yield ()
            return
        def rowfill(j, rem, cur):
            if j == b:
                if rem == 0: yield tuple(cur)
                return
            for x in range(min(rem, colrem[j]) + 1):
                cur.append(x)
                yield from rowfill(j + 1, rem - x, cur)
                cur.pop()
        for r in rowfill(0, rows[i], []):
            nc = tuple(c - x for c, x in zip(colrem, r))
            for rest in rec(i + 1, nc):
                yield (r,) + rest
    yield from rec(0, tuple(cols))

def is_part(v): return all(v[i] >= v[i + 1] for i in range(len(v) - 1))

def chain_ok(M):
    """partial column sums: partitions, and two-row admissible steps"""
    a, b = len(M), len(M[0])
    prev = [0] * a
    for j in range(b):
        cur = [prev[i] + M[i][j] for i in range(a)]
        if not is_part(cur): return False
        for i in range(a - 2):
            if cur[i + 2] > prev[i]: return False
        if a >= 2 and j == 0 and any(cur[i] for i in range(2, a)): return False
        prev = cur
    return True

def transpose(M): return tuple(zip(*M))

def shells_ok(M):
    a, b = len(M), len(M[0])
    H = [0] * max(a, b)
    for i in range(a):
        for j in range(b):
            H[max(i, j)] += M[i][j]
    return is_part(H)

def conj_support(lam, mu):
    out = set()
    for M in contingency(lam, mu):
        if chain_ok(M) and chain_ok(transpose(M)) and shells_ok(M):
            out.add(M)
    return out

if __name__ == "__main__":
    fn = sys.argv[1]
    res = pickle.load(open(fn, 'rb'))
    actual = {}
    for M in res:
        key = (tuple(map(sum, M)), tuple(map(sum, zip(*M))))
        actual.setdefault(key, set()).add(M)
    a, b = len(next(iter(res))), len(next(iter(res))[0])
    nmax = max(sum(k[0]) for k in actual)
    bad = 0; tot = 0
    for n in range(1, nmax + 1):
        for lam in partitions(n):
            if len(lam) > a: continue
            for mu in partitions(n):
                if len(mu) > b: continue
                L = lam + (0,) * (a - len(lam)); Mu = mu + (0,) * (b - len(mu))
                pred = conj_support(L, Mu)
                act = actual.get((L, Mu), set())
                tot += 1
                if pred != act:
                    bad += 1
                    if bad <= 12:
                        print("MISMATCH", L, Mu, "extra predicted:", sorted(pred - act), "missing:", sorted(act - pred))
    print(fn, "pairs tested:", tot, "mismatches:", bad)

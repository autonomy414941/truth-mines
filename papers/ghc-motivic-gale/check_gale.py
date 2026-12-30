"""Two finite checks of the constants in motivic Gale duality."""

from collections import Counter
from itertools import combinations, product
from math import comb


def excess(m, h, n):
    """Sum over the supports of phase differences, with all characters nonzero."""
    return n**(m-h-1) * sum(
        (-1)**s * comb(m, s) *
        sum(comb(m-s, j) * (-n)**(h-s-j) for j in range(h-s+1))
        for s in range(h+1)
    )


def eliminate(m, p, r):
    """All dimension r row spaces over F_p, paired with their orthogonals."""
    for J in combinations(range(m), r):
        F = tuple(i for i in range(m) if i not in J)
        pairs = [(a, b) for a in J for b in F if a < b]
        for values in product(range(p), repeat=len(pairs)):
            A = dict(zip(pairs, values))
            P = tuple(tuple(int(i == j) if j in J else A.get((i, j), 0)
                            for j in range(m)) for i in J)
            Q = tuple(tuple(int(i == j) if j in F else -A.get((j, i), 0) % p
                            for j in range(m)) for i in F)
            yield P, Q, J, F


def logs(B, pivots, p, log):
    """Each point in the projective torus is normalized at the first pivot."""
    out = []
    for t in product(range(1, p), repeat=len(B)-1):
        v = (1,)+t
        x = [0]*len(B[0])
        for i, j in enumerate(pivots):
            x[j] = v[i]
        for j in range(len(x)):
            if j not in pivots:
                x[j] = sum(u*row[j] for u, row in zip(v, B)) % p
                if not x[j]:
                    break
        else:
            out.append(tuple(log[j] for j in x))
    return out


def chars(vectors, b, n):
    return Counter(sum(u*v for u, v in zip(t, b)) % n for t in vectors)


def multiply(a, b, n):
    c = Counter()
    for i, u in a.items():
        for j, v in b.items():
            c[(i+j) % n] += u*v
    return c


def normal(a, n):
    """Remainder modulo the cyclotomic polynomial."""
    poly = {2: (1, 1), 3: (1, 1, 1), 4: (1, 0, 1), 6: (1, -1, 1)}[n]
    s = len(poly)-1
    v = [a[i] for i in range(n)]
    for j in reversed(range(s, n)):
        for k in range(s):
            v[j-s+k] -= poly[k]*v[j]
    return tuple(v[:s])


def fermat(m, p, log):
    return [tuple(log[j] for j in (1,)+x)
            for x in product(range(1, p), repeat=m-1) if (1+sum(x)) % p == 0]


def compare(P, Q, J, F, p, n, log, ferm):
    X = logs(P, J, p, log)
    Y = logs(Q, F, p, log)
    h = len(Q)-1
    nz = 0
    for b, g in ferm.items():
        x = normal(chars(X, b, n), n)
        y = chars(Y, tuple(-u for u in b), n)
        assert tuple(p**h*v for v in x) == normal(multiply(g, y, n), n)
        nz += int(any(x))
    return nz


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    tests = 0
    for n in range(2, 21):
        for m in range(2, 36):
            for h in range(m-1):
                assert excess(m, h, n) == (-1)**h*n**(m-1)
                tests += 1
    print("excess", tests)
    for m, p, n, gen in [(2, 3, 2, 2), (4, 3, 2, 2), (6, 3, 2, 2),
                         (4, 5, 4, 2), (4, 7, 3, 3), (3, 7, 6, 3)]:
        log = {pow(gen, j, p): j % n for j in range(p-1)}
        assert len(log) == p-1
        Z = fermat(m, p, log)
        ferm = {b: chars(Z, b, n) for b in product(range(1, n), repeat=m)
                if not sum(b) % n}
        count = pos = 0
        for r in range(1, m):
            for P, Q, J, F in eliminate(m, p, r):
                pos += compare(P, Q, J, F, p, n, log, ferm)
                count += 1
        print("m p N", m, p, n, "spaces", count, "identities", count*len(ferm),
              "nonzero", pos)


if __name__ == "__main__":
    main()

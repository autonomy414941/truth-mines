"""A second test of the integral sign, using only the raw quaternion data.

Reconstruct the finite specialization from the normalized five-term
presentation. Check every pair of residues including collisions. Find
the oriented prime by Newton sums in the cubic. Compute all columns
directly in the residue field.

Python 3.10+, standard library, assertions enabled.
"""

from itertools import product
from math import isqrt

from data import C_LABELS, C_CHAIN, F_LABELS, F_CHAIN


if not __debug__:
    raise RuntimeError("Checks require assertions")


def functional(q):
    """Sparse elimination for a normalized presentation with L(0)=1."""
    pivots = {}

    def impose(terms, value=0):
        row = {}
        for a, x in terms:
            row[x] = (row.get(x, 0) + a) % 3
            if not row[x]:
                del row[x]
        while row:
            k = min(row)
            t = row.pop(k)
            if k not in pivots:
                pivots[k] = ({j: v*t % 3 for j, v in row.items()}, value*t % 3)
                return
            prev, rhs = pivots[k]
            value = (value-t*rhs) % 3
            for j, v in prev.items():
                row[j] = (row.get(j, 0)-t*v) % 3
                if not row[j]:
                    del row[j]
        assert value % 3 == 0

    impose([(1, 0)], 1)
    impose([(1, 1)])
    inv = [0]+[pow(j, -1, q) for j in range(1, q)]
    for x in range(2, q):
        impose([(1, x), (1, inv[x])])
        impose([(1, x), (1, (1-x) % q)], 1)
    for x in range(2, q):
        for y in range(2, q):
            if len(pivots) == q:
                break
            u, v = y*inv[x] % q, (1-x)*inv[1-y] % q
            impose([(1, x), (-1, y), (1, u), (-1, u*v % q), (1, v)])
        if len(pivots) == q:
            break
    assert len(pivots) == q
    values = [0]*q + [2]  # index q denotes infinity
    for j in reversed(range(q)):
        row, rhs = pivots[j]
        values[j] = (rhs-sum(values[h]*a for h, a in row.items())) % 3
    return values


def projective_test(p, v):
    """Resolve a five-term relation by the two residues, allowing infinity."""
    pts = [(j, 1) for j in range(p)] + [(1, 0)]
    inv = [0]+[pow(x, -1, p) for x in range(1, p)]

    def div(a, b):
        if b % p == 0:
            assert a % p
            return p
        return a*inv[b % p] % p

    for x, (a, b) in enumerate(pts):
        assert (v[x]+v[div(b, a)]) % 3 == 0
        assert (v[x]+v[div(b-a, b)]) % 3 == 1
        for y, (c, d) in enumerate(pts):
            if x == y and x in (0, 1, p):
                # In the three indeterminate cases the missing non-fixed
                # residue runs through the whole projective line.
                for z, (i, j) in enumerate(pts):
                    u, uv, w = {0: (z, z, 1), 1: (1, z, z),
                                p: (z, 1, div(j, i))}[x]
                    assert (v[u]-v[uv]+v[w]) % 3 == 0
            else:
                u = div(c*b, a*d)
                w = div((b-a)*d, b*(d-c))
                uv = div((b-a)*c, a*(d-c))
                assert (v[x]-v[y]+v[u]-v[uv]+v[w]) % 3 == 0


def roots(q):
    """Return the inert and split primes and the oriented square root."""
    assert all(q % d for d in range(2, isqrt(q)+1))
    assert q % 3 == 2 and q % 9 != 8
    Y = [a for a in range(q) if (a*a-a-1) % q == 0]
    assert len(Y) == 2
    pairs = [([b for b in range(q) if (b**3-3*b-2*(a-1)) % q == 0], a)
             for a in Y]
    (none, y), (zs, yy) = sorted(pairs)
    assert not none and len(zs) == 3
    # P_q+2 - P_2q+1 is (z-z^(q^2))(z^(q^2)-z^q)(z^q-z).
    trace = [3, 0, 6]
    while len(trace) <= 2*q+1:
        trace.append((3*trace[-2]+2*(y-1)*trace[-3]) % q)
    delta = (trace[q+2]-trace[2*q+1]) % q
    t = y*delta*pow(6, -1, q) % q
    assert t*t % q == 3*y % q and t != 0
    ii = [a for a in range(q) if (a*a+1) % q == 0]
    assert len(ii) == 2
    return y, t, yy, zs, ii


def specialized(q, table, y, t, i, labels, chain):
    def val(a):
        return sum((u+y*v)*t**j for j, (u, v) in
                   enumerate(zip(a[::2], a[1::2]))) % q

    columns = []
    for g in labels:
        a, b, c, d = map(val, g)
        columns.append(((2*(a+i*b)+c+i*d) % q, (2*(-c+i*d)+a-i*b) % q))

    def det(j, k):
        a, b = columns[j]
        c, d = columns[k]
        return (a*d-b*c) % q

    total = 0
    for w, j, k, l in chain:
        num, den = det(0, k)*det(j, l) % q, det(0, l)*det(j, k) % q
        assert num or den
        total += w*table[num*pow(den, -1, q) % q if den else q]
    return total % 3


def verify(q):
    table = functional(q)
    projective_test(q, table)
    y, t, yy, zs, ii = roots(q)
    c = [specialized(q, table, y, u, i, C_LABELS, C_CHAIN)
         for u, i in product([t, q-t], ii)]
    f = [specialized(q, table, yy, z, i, F_LABELS, F_CHAIN)
         for z, i in product(zs, ii)]
    anti = (sum(c[:2])-sum(c[2:])) % 3  # two half-transfers
    trace = 2*sum(f) % 3
    theta = ((q*q-1)//3) % 3
    print(q, "oriented (y,t)", (y, t), "split y", yy, "C", c, "F", f,
          "anti", anti, "trace", trace, "theta", theta)
    assert trace == 1 and anti*theta % 3 == 2
    assert (-anti)*theta % 3 != 2


if __name__ == "__main__":
    for q in (41, 389, 569, 821):
        verify(q)

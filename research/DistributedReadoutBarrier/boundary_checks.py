"""Exact certificates for the folded subset clock.

A Pauli frame removes every transition except the final holonomy.
We check the full scalar sectors on all clock subsets, not only on
radial states, and verify the path conductances on larger instances.
No numerical spectral solver or external package is used.
"""

from fractions import Fraction as F
from math import comb


def arcsine(d):
    a = [F(1)]
    for i in range(d):
        a.append(a[-1]*F(2*i+1, 2*i+2))
        assert a[-1] == F(comb(2*i+2, i+1), 4**(i+1))
        assert 4*(i+1)*a[-1]**2 >= 1
    p = [a[t]*a[d-t] for t in range(d+1)]
    assert p == p[::-1] and sum(p) == 1
    return p


def amplitude(q):
    assert 0 < q <= 1
    # Largest dyadic power of two whose square does not exceed q.
    u = F(1, 2**max(0, (q.denominator.bit_length()-q.numerator.bit_length()-1)//2))
    while u*u > q:
        u /= 2
    assert u*u <= q < 4*u*u
    return u


def conductance(d, p):
    return [1/(F(d, d-t)/p[t] + F(d, t+1)/p[t+1]) for t in range(d)]


def check_weights(d):
    p = arcsine(d)
    w = conductance(d, p)
    assert sum(1/x for x in w) == 2*d*sum(1/(t*p[t]) for t in range(1, d+1))
    assert sum(1/x for x in w) <= 16*d*d
    a = [amplitude(p[t]/comb(d, t)) for t in range(d+1)]
    assert a == a[::-1]
    pp = [comb(d, t)*a[t]**2 for t in range(d+1)]
    wp = conductance(d, pp)
    assert all(x/4 < y <= x for x, y in zip(p, pp, strict=True))
    assert all(x/4 < y <= x for x, y in zip(w, wp, strict=True))
    for t in range(d):
        # The walk assigns equal edge conductance at each fixed lower weight.
        c = (a[t]**2 * a[t+1]**2)/(a[t]**2 + a[t+1]**2)
        assert wp[t] == F(comb(d, t)*(d-t), d)*c
    assert 4/p[0]+sum(1/x for x in w) <= 24*d*d
    assert 4/pp[0]+sum(1/x for x in wp) <= 96*d*d
    return a


def check_shor(d):
    # d disjoint GHZ rows. A logical bit has a definite X parity in
    # every row. Z on one representative of each row flips the bit.
    N = d*d
    row = [(2**d-1) << (i*d) for i in range(d)]
    stab = [(0, 3 << (i*d+j)) for i in range(d) for j in range(d-1)]
    stab += [(row[i] ^ row[i+1], 0) for i in range(d-1)]
    logical_x = 0, sum(1 << (i*d) for i in range(d))
    logical_z = row[0], 0

    def anti(p, q):
        return (((p[0] & q[1]) ^ (p[1] & q[0])).bit_count() & 1) != 0
    assert len(stab) == N-1
    assert all(not anti(g, h) for g in stab for h in stab+[logical_x, logical_z])
    assert anti(logical_x, logical_z) and logical_x[1].bit_count() == d
    # Independent rank calculation on the generator table.
    pivots = {}
    for x, z in stab:
        v = x | (z << N)
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        assert v
        pivots[v.bit_length()] = v
    # Directly check all Paulis below distance at small sizes.
    if d <= 4:
        from itertools import combinations, product
        for w in range(1, d):
            for s in combinations(range(N), w):
                for letters in product((1, 2, 3), repeat=w):
                    p = tuple(sum(((u >> b) & 1) << j
                                  for j, u in zip(s, letters, strict=True))
                              for b in range(2))
                    if all(not anti(g, p) for g in stab):
                        assert not anti(logical_x, p) and not anti(logical_z, p)


def sectors(d, a):
    # x=0 is the shared endpoint. x=full is folded into it.
    full = 2**d-1
    for sign, penalty in ((1, 0), (1, 1), (-1, 0), (-1, 1)):
        M = [[F(0) for _ in range(full)] for _ in range(full)]
        M[0][0] = F(penalty, 3)
        for j in range(d):
            # The two check classes must be disjoint unions of edges.
            used = [set(), set()]
            for x in range(full):
                if x >> j & 1:
                    continue
                up = x | (1 << j)
                y = up % full
                closing = int(up == full)
                assert x != y and {x, y}.isdisjoint(used[closing])
                used[closing].update((x, y))
                u, v = a[x.bit_count()], a[up.bit_count()]
                val = sign if closing else 1
                P = [[v*v, -val*u*v], [-val*u*v, u*u]]
                scale = u*u+v*v
                assert all(sum(P[r][k]*P[k][s] for k in (0, 1)) == P[r][s]*scale
                           for r in (0, 1) for s in (0, 1))
                for i, t in enumerate((x, y)):
                    for k, b in enumerate((x, y)):
                        M[t][b] += P[i][k]/(3*d*scale)
        yield sign, penalty, M


def above(M, e):
    """Strict positive definiteness by exact symmetric elimination."""
    n = len(M)
    A = [r[:] for r in M]
    for i in range(n):
        A[i][i] -= e
    for j in range(n):
        if A[j][j] <= 0:
            return False
        for k in range(j+1, n):
            if not A[k][j]:
                continue
            scale = A[k][j]/A[j][j]
            for i in range(k, n):
                A[i][k] -= scale*A[i][j]
    return True


def check_all_sectors(d, a):
    bad = []
    for s, p, M in sectors(d, a):
        if (s, p) == (1, 0):
            v = [a[x.bit_count()] for x in range(len(M))]
            assert all(not sum(a*b for a, b in zip(row, v, strict=True)) for row in M)
        else:
            assert above(M, F(1, 72*d*d))
            bad.append(M)
    # Two-sided bracket for d^2 times the lowest NO energy.
    den = 4096
    lo, hi = 0, 12*den
    while hi-lo > 1:
        m = (lo+hi)//2
        if all(above(M, F(m, den*d*d)) for M in bad):
            lo = m
        else:
            hi = m
    assert all(above(M, F(lo, den*d*d)) for M in bad)
    assert not all(above(M, F(hi, den*d*d)) for M in bad)
    print(f"d={d}, {2**d-1} clock sites, {lo}/{den} < d^2 E_NO <= {hi}/{den}")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for d in (2, 3, 4, 5, 6, 7, 8, 16, 33, 64, 128, 257, 512):
        a = check_weights(d)
        if d <= 8:
            check_shor(d)
        if d <= 6:
            check_all_sectors(d, a)
    print("Full sector elimination through d=6, Shor checks through d=8, weights through d=512")


if __name__ == "__main__":
    main()

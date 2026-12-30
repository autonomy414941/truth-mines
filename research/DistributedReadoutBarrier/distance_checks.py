"""Exact signed-mode and omitted-port checks for nondemolition readout.

Run next to decoder_checks.py (or terminal_decoder.py in the topic notes).
The only dependency is the standard library.  Fractions here are angles
in units of pi.  No numerical evaluation of a complex exponential is used.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
import sys

sys.dont_write_bytecode = True
try:
    from decoder_checks import tensor, dot
except ModuleNotFoundError:
    from terminal_decoder import tensor, dot


def weight(x):
    return x.bit_count()


def projectors(U, denom):
    """Decode, copy and reverse, retaining every syndrome."""
    assert all(dot(a, b) == denom**2*(i == j)
               for i, a in enumerate(U) for j, b in enumerate(U))
    P = [[[sum(U[2*t+y][i]*U[2*t+y][j] for t in range(16)) for j in range(32)]
          for i in range(32)] for y in range(2)]
    for i, j in product(range(32), repeat=2):
        assert P[0][i][j]+P[1][i][j] == denom**2*(i == j)
        for a, b in product(range(2), repeat=2):
            assert dot(P[a][i], P[b][j]) == denom**2*P[a][i][j]*(a == b)
    return P


def basis_change(U):
    """Real orthogonal logical rotations chosen independently by syndrome."""
    rows = []
    for t in range(16):
        a, b = ((5, 0), (3, 4), (4, -3), (0, 5))[t % 4]
        rows += [[a*l + b*r for l, r in zip(U[2*t], U[2*t+1], strict=True)],
                 [a*r - b*l for l, r in zip(U[2*t], U[2*t+1], strict=True)]]
    return rows


def mode_table(P, denom):
    """Full Pauli expansion in the real I, X, Z, XZ basis."""
    table = {}
    for x, z in product(range(32), repeat=2):
        vals = [sum((-1)**weight(z & j)*P[b][j ^ x][j] for j in range(32))
                for b in (0, 1)]
        if not x | z:
            assert vals == [16*denom**2]*2
        else:
            assert vals[0] == -vals[1]
            if weight(x | z) < 3:
                assert not any(vals)
        if any(vals):
            table[x, z] = tuple(vals)
    # Invert the expansion without reading any omitted coefficients.
    for b, i, j in product(range(2), range(32), range(32)):
        total = sum(v[b]*(-1)**weight(z & j) for (x, z), v in table.items() if i == j ^ x)
        assert total == 32*P[b][i][j]
    return table


def held_trace(P, table):
    """Direct Bell contraction with arbitrary held-share matrix units."""
    count = 0
    for h in range(3):
        for chosen in combinations(range(5), h):
            held = sum(1 << i for i in chosen)
            ext = 31 ^ held
            H = [i for i in range(32) if not i & ext]
            X = [i for i in range(32) if not i & held]
            for x, z, a, c in product(X, X, H, H):
                vals = [sum((-1)**weight(z & j)*P[b][a | (j ^ x)][c | j]
                            for j in X) for b in (0, 1)]
                if x | z:
                    assert vals[0] == -vals[1]
                if weight(x | z) < 3-h:
                    assert vals[0] == vals[1]
                count += 1
            for (x, z) in table:
                assert not x | z or weight((x | z) & ext) >= 3-h
    return count


def angle(A, d, x, avoid):
    """A is the set of positive support labels. Omitted maximum is d-1."""
    denom = d-weight(avoid)
    assert denom > 0
    return F(min([denom] + [weight((x ^ a) & ~avoid) for a in A]), denom)


def joint_phase():
    """All 4^5 activity patterns of two blocks sharing five senders.

    A two-bit port symbol specifies whether each block is nonidentity.
    Both active and both inactive are positive. Exactly one active is
    negative. Keep every support pattern of weight at least three.
    """
    words = list(product(range(4), repeat=5))
    plus, minus = set(), set()
    for w in words:
        h = [sum(bool(x & mask) for x in w) for mask in (1, 2)]
        if all(s == 0 or s >= 3 for s in h):
            (plus if (not h[0]) == (not h[1]) else minus).add(w)
    def distance(x, a):
        return sum((u != v) << i for i, (u, v) in enumerate(zip(x, a, strict=True)))
    assert min(weight(distance(x, a)) for x in minus for a in plus) == 3
    avoid = [u for u in range(32) if weight(u) < 3]
    local = {u: {} for u in avoid}
    for x in words:
        diffs = {distance(x, a) for a in plus}
        angles = {u: F(min([3-weight(u)] + [weight(r & ~u) for r in diffs]), 3-weight(u))
                  for u in avoid}
        for u, value in angles.items():
            assert abs(angles[0] - value) <= F(weight(u), 3)
            if x in plus:
                assert value == 0
            if x in minus:
                assert value == 1
            key = tuple(x[j] for j in range(5) if not (u >> j) & 1)
            assert local[u].setdefault(key, value) == value
    # Empty positive set is also allowed in the extension theorem.
    assert all(angle([], 3, 0, u) == 1 for u in avoid)
    print(f"Overlapping blocks, {len(plus)} positive and {len(minus)} negative supports, "
          f"{len(words)*len(avoid)} exact phase restrictions")


def shor():
    """Expansion of the corrected Shor readout on m^2 qubits.

    Its logical sign is a majority of the m row X parities. Each
    nonconstant Fourier character acts on a union of complete rows.
    """
    for m in (3, 5, 7, 9, 15, 31, 63):
        coeff = []
        for k in range(m+1):
            c = sum((-1)**u*comb(k, u)*comb(m-k, v)*(1 if 2*(u+v) < m else -1)
                    for u in range(k+1) for v in range(m-k+1))
            coeff.append(c)
        assert sum(comb(m, k)*c*c for k, c in enumerate(coeff)) == 4**m
        assert all((c != 0) == (k % 2 == 1) for k, c in enumerate(coeff))
        for negatives in range(m+1):
            val = sum((-1)**i*comb(negatives, i)*comb(m-negatives, j)*coeff[i+j]
                      for i in range(negatives+1) for j in range(m-negatives+1))
            assert val == (2**m if 2*negatives < m else -2**m)
        for t in (0, 1, m//2, m-1):
            for r in range(m+1):
                for lost in range(min(t, r)+1):
                    small = F(min(m-t, r-lost), m-t)
                    assert abs(F(r, m) - small) <= F(t, m)
                    if r in (0, m):
                        assert small == F(r, m)
    print("Corrected Shor majority, exact transforms through 3,969 physical qubits")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    U, _ = tensor()
    for V, denom in ((U, 4), (basis_change(U), 20)):
        P = projectors(V, denom)
        T = mode_table(P, denom)
        counts = Counter(weight(x | z) for (x, z) in T)
        print(f"Five-qubit columns, denominator {denom}, weights {sorted(counts.items())}, "
              f"{held_trace(P, T)} partial contractions")
    joint_phase()
    shor()


if __name__ == "__main__":
    main()

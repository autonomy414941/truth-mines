#!/usr/bin/env python3
"""Exact rational oracle for the width-L window chain of the oriented bond right edge.

Written from the model definition, independently of the C++ algorithm (no
continuation transform, no suffix recurrence): for each state it enumerates the
first wet child J and every new window directly.

  state s     : L-1 bits, bit i = occupancy at offset i+1 behind the tip
  a[-1] = 0, a[0] = 1, a[k] = bit k-1 of s for 1 <= k <= L-1, a[k] = 1 for k >= L
  child j     : wet with prob q(a[j-1] + a[j]); q = (0, p, 2p - p^2)
  J           : first wet child, edge move 1 - 2J, new bit k-1 = child J+k
"""
from fractions import Fraction
import random


def probs(pnum, pbits):
    p = Fraction(pnum, 2 ** pbits)
    return (Fraction(0), p, 2 * p - p * p)


def occ(L, s, k):
    if k == -1:
        return 0
    if k == 0:
        return 1
    if k <= L - 1:
        return (s >> (k - 1)) & 1
    return 1


def kernel(L, s, q):
    """Return ({(jkey, s_new): prob}, E[1 - 2J]); jkey is j for J = j <= L, 'tail' for J >= L+1."""
    r = q[2]
    nb = L - 1
    out = {}
    surv = Fraction(1)
    edrift = Fraction(0)

    def window_dist(weight, qs):
        for sp in range(2 ** nb):
            w = weight
            for m in range(nb):
                w *= qs[m] if (sp >> m) & 1 else 1 - qs[m]
                if not w:
                    break
            if w:
                yield sp, w

    for j in range(L + 1):
        qj = q[occ(L, s, j - 1) + occ(L, s, j)]
        pj = surv * qj
        if pj:
            qs = [q[occ(L, s, j + m - 1) + occ(L, s, j + m)] for m in range(1, L)]
            for sp, w in window_dist(pj, qs):
                out[(j, sp)] = out.get((j, sp), 0) + w
            edrift += pj * (1 - 2 * j)
        surv *= 1 - qj
    if surv:
        # Children L+1, L+2, ... have two filled parents: geometric with success r.
        ej = (L + 1) + (1 - r) / r
        edrift += surv * (1 - 2 * ej)
        for sp, w in window_dist(surv, [r] * nb):
            out[("tail", sp)] = w
    total = sum(out.values())
    assert total == 1, (s, total)
    return out, edrift


_KERNELS = {}


def all_kernels(L, pnum, pbits):
    key = (L, pnum, pbits)
    if key not in _KERNELS:
        q = probs(pnum, pbits)
        _KERNELS[key] = [kernel(L, s, q) for s in range(2 ** (L - 1))]
    return _KERNELS[key]


def exact_T(L, pnum, pbits, S, H):
    """Exact (T H)(s) = S E_s[1-2J] + E_s[H(s')] for every state, as Fractions."""
    res = []
    for ker, ed in all_kernels(L, pnum, pbits):
        v = S * ed
        for (_, sp), w in ker.items():
            v += w * H[sp]
        res.append(v)
    return res


def stationary_drift(L, pnum, pbits):
    """Exact long-run edge drift g of the window chain (Fraction), via pi P = pi."""
    q = probs(pnum, pbits)
    n = 2 ** (L - 1)
    P = [[Fraction(0)] * n for _ in range(n)]
    d = []
    for s in range(n):
        ker, ed = kernel(L, s, q)
        d.append(ed)
        for (_, sp), w in ker.items():
            P[s][sp] += w
    # Solve pi (P - I) = 0 with sum(pi) = 1: rows of the system are columns of P - I.
    A = [[P[s][t] - (1 if s == t else 0) for s in range(n)] for t in range(n)]
    A[-1] = [Fraction(1)] * n
    b = [Fraction(0)] * (n - 1) + [Fraction(1)]
    m = [row[:] + [bv] for row, bv in zip(A, b)]
    for c in range(n):
        piv = next(r for r in range(c, n) if m[r][c] != 0)
        m[c], m[piv] = m[piv], m[c]
        inv = 1 / m[c][c]
        m[c] = [x * inv for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    pi = [m[r][n] for r in range(n)]
    assert all(x >= 0 for x in pi)
    return sum(x * y for x, y in zip(pi, d)), pi


def simulate_kernel(L, s, p, nsamples, seed, depth=None):
    """Monte Carlo of one step with explicit lattice positions and explicit bonds.

    The tip is at position 0. Wet parents sit at positions -2k. Every parent owns
    two bonds, to x-1 and to x+1, each open with probability p. Sites at offsets
    >= L behind the tip are wet. Returns {(jkey, s_new): count}.
    """
    rng = random.Random(seed)
    depth = depth or L + 60
    wet0 = {}
    for k in range(depth + 1):
        if k == 0:
            wet0[0] = True
        elif k <= L - 1:
            wet0[-2 * k] = bool((s >> (k - 1)) & 1)
        else:
            wet0[-2 * k] = True
    counts = {}
    for _ in range(nsamples):
        wet1 = set()
        for x, w in wet0.items():
            if not w:
                continue
            if rng.random() < p:
                wet1.add(x + 1)
            if rng.random() < p:
                wet1.add(x - 1)
        tip = max(wet1)
        J = (1 - tip) // 2
        if J + L > depth:
            continue  # far tail (probability ~ (1-r)^60); not compared
        sp = 0
        for m in range(1, L):
            if tip - 2 * m in wet1:
                sp |= 1 << (m - 1)
        key = ("tail" if J >= L + 1 else J, sp)
        counts[key] = counts.get(key, 0) + 1
    return counts

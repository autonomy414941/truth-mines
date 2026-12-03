"""Independent exact reference for the windowed right-edge generator.

This module does not use the bit tricks or the factorisation of the fast engine.
It rebuilds the occupied set of the dominating process, lists every jump literally,
re-reads the window after each jump, and evaluates with Python integers.

Window state s has M = m + n bits; bit i-1 is the occupancy of site -i relative to
the tip at 0. Every site at or behind -(M+1) is occupied, and the tip is occupied.
"""


def occupied_sites(s, M):
    """Occupied sites of the window [-M, 0]; the tip 0 is always occupied."""
    occ = {0}
    for i in range(1, M + 1):
        if (s >> (i - 1)) & 1:
            occ.add(-i)
    return occ


def jumps(s, M, lam, den):
    """Every jump from state s as (rate numerator, edge displacement, new state).

    Rates are multiples of 1/den: a death has rate den/den = 1 and a birth onto an
    empty site with k occupied neighbours has rate k*lam/den. Sites behind the window
    stay occupied and never die (this only adds particles, so it dominates).
    """
    occ = occupied_sites(s, M)

    def occupied(z, sites):
        return z <= -(M + 1) or z in sites

    events = []
    for z in range(-M, 1):
        if z in occ:
            events.append((den, occ - {z}))
    for z in range(-M, 2):
        if not occupied(z, occ):
            k = int(occupied(z - 1, occ)) + int(occupied(z + 1, occ))
            if k:
                events.append((lam * k, occ | {z}))
    out = []
    for rate, occ2 in events:
        tip = max(occ2) if occ2 else -(M + 1)
        s2 = 0
        for i in range(1, M + 1):
            if occupied(tip - i, occ2):
                s2 |= 1 << (i - 1)
        out.append((rate, tip, s2))
    return out


class Certificate:
    """Potential numerator N(s) = U[x].V[y] + f[x] with Python integers, rows cached."""

    def __init__(self, U, V, f, D, m, n):
        self.U, self.V, self.f = U, V, f
        self.D, self.m, self.n = int(D), m, n
        self._u, self._v = {}, {}

    def numerator(self, s):
        x = s & ((1 << self.m) - 1)
        y = s >> self.m
        if x not in self._u:
            self._u[x] = [int(a) for a in self.U[x]]
        if y not in self._v:
            self._v[y] = [int(b) for b in self.V[y]]
        return sum(a * b for a, b in zip(self._u[x], self._v[y])) + int(self.f[x])


def value(cert, s, lam, den):
    """den*D*(generator applied to edge + N/D) at state s, as an exact integer."""
    M = cert.m + cert.n
    ns = cert.numerator(s)
    return sum(rate * (shift * cert.D + cert.numerator(s2) - ns)
               for rate, shift, s2 in jumps(s, M, lam, den))


def exhaustive_max(cert, lam, den):
    """Maximum over all states and the smallest state attaining it, plus all values."""
    M = cert.m + cert.n
    vals = [value(cert, s, lam, den) for s in range(1 << M)]
    best = max(vals)
    return best, vals.index(best), vals

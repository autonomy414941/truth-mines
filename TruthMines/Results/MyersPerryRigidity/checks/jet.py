"""Independent local coefficient check in the null product gauge.

Compute the first two potentially nonzero coefficients of 2 δRic using
the coordinate connection and its variation.  No field equation for the
background or variation is imposed here.  Indices 0,1,2..4 mean s,v,A.
At the base point choose a linear angular frame with q = I.  Keep ω_A
and its arbitrary angular derivatives, so the frame need not be horizontal
and dω is unrestricted.  All comparisons are exact polynomial identities.
"""

from functools import cache
from itertools import product

import sympy as sp

I = range(5)
S, V = 0, 1
angular = range(2, 5)
tangent = range(1, 5)
m = sp.Symbol("m")
omega = (0, 1, *sp.symbols("w2:5"))


def symmetric(name, i, j):
    return sp.Symbol(f"{name}_{min(i, j)}{max(i, j)}")


def require_zero(expr, key):
    value = sp.expand(expr)
    if value != 0:
        raise ArithmeticError((key, value))


def g(i, j):
    if i == S or j == S:
        return omega[max(i, j)]
    return int(i == j and i in angular)


def inv(i, j):
    i, j = sorted((i, j))
    if i == S:
        return int(j == V)
    if i == V:
        return sum(omega[a] ** 2 for a in angular) if j == V else -omega[j]
    return int(i == j)


def dg(r, i, j):
    """Stationary q along v, invariant ω and ∂s g_vi = -2ω_i."""
    i, j = sorted((i, j))
    if i == S:
        if j in angular and r in angular:
            return sp.Symbol(f"dw{j}_{r}")
        return 0
    if i == V:
        return -2 * omega[j] if r == S else 0
    return 0 if r == V else symmetric(f"dg{r}", i, j)


@cache
def dinv(r, i, j):
    return -sum(inv(i, a) * dg(r, a, b) * inv(b, j) for a, b in product(I, repeat=2))


def lower(d, i, j, k):
    return d(i, j, k) + d(j, i, k) - d(k, i, j)


@cache
def gamma(k, i, j):
    return sum(inv(k, a) * lower(dg, i, j, a) for a in I) / sp.Integer(2)


def check(slots):
    """π=s^m h+s^(m+1)R+..., zero s slots.  Keep all slots of R."""
    def h(i, j, name="h"):
        return symmetric(name, i, j) if i in slots and j in slots else 0

    def dp(r, i, j):  # [s^(m-1)] ∂r π_ij
        return m * h(i, j) if r == S else 0

    def ddp(first, r, t, i, j):  # ∂r ∂t π_ij, degrees m-2 then m-1
        if r == t == S:
            if first:
                return m * (m - 1) * h(i, j)
            return m * (m + 1) * symmetric("R", i, j) if min(i, j) > S else 0
        if not first and min(r, t) == S:
            return m * h(i, j, f"dh{max(r, t)}")
        return 0

    @cache
    def c(k, i, j):  # [s^(m-1)] 2δΓ
        return sum(inv(k, a) * lower(dp, i, j, a) for a in I)

    @cache
    def dc(first, r, k, i, j):
        # Differentiate 2δΓ = g⁻¹ lower(∂π) - 2 g⁻¹ π Γ.
        # Undifferentiated π starts at m.  Only the ∂∂π term can
        # start at m-2, so only its coefficient needs ∂s(g⁻¹).
        def piece(a):
            d2 = lambda t, b, d: ddp(first, r, t, b, d)
            return inv(k, a) * lower(d2, i, j, a)

        value = sum(piece(a) for a in I)
        if first:
            return value
        d2low = lambda t, b, d: ddp(True, r, t, b, d)
        value += sum(dinv(S, k, a) * lower(d2low, i, j, a) +
                     dinv(r, k, a) * lower(dp, i, j, a) for a in I)
        value -= 2 * sum(inv(k, a) * dp(r, a, b) * gamma(b, i, j)
                         for a, b in product(I, repeat=2))
        return value

    def ric(first, i, j):
        value = sum(dc(first, k, k, i, j) - dc(first, j, k, i, k) for k in I)
        if first:
            return value
        return value + sum(
            c(k, k, a) * gamma(a, i, j) + gamma(k, k, a) * c(a, i, j)
            - c(k, j, a) * gamma(a, i, k) - gamma(k, j, a) * c(a, i, k)
            for k, a in product(I, repeat=2)
        )

    if slots == tangent:
        for j in tangent:
            require_zero(ric(True, S, j) - m * (m - 1) * h(V, j), ("si", j))
        # Negative control. Vanishing of just the value h_v2 at a
        # point would leave the angular derivative in the AB equation.
        rogue = h(V, 2, "dh2")
        require_zero(sp.expand(ric(False, 2, 2)).coeff(rogue) - 2*m, "mixed derivative")
        return
    for i, j in product(tangent, repeat=2):
        require_zero(ric(True, i, j), ("tangent", i, j))
        # ric computes twice the variation. The AB transport formula
        # uses the undoubled equation.
        residual = ric(False, i, j) + 2 * m * (h(i, j, "dh1") + m * h(i, j))
        for order in (1, 2, m):
            require_zero(sp.sympify(residual).subs(m, order), ("transport", i, j, order))


if __name__ == "__main__":
    for row, col in product(I, repeat=2):
        require_zero(sum(g(row, a)*inv(a, col) for a in I) - int(row == col), "inverse")
    require_zero(dinv(S, S, S) - 2, "gravity")
    check(tangent)
    check(angular)
    print("PASS: null-gauge Ricci coefficients, mixed derivative control and all tangent slots")

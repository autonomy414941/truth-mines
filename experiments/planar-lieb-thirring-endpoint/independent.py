#!/usr/bin/env python3
"""Independent exact finite controls (Python standard library only, deterministic).

t = log r; nodes t_0 < ... < t_n, rational lengths h_e > 0, left end free, right
end Dirichlet (u_n = 0); Q(u) = sum_e (u_e - u_{e+1})^2 / h_e - sum_j m_j u_j^2, m_j >= 0.
A. Zeros in (t_0, t_n) of the zero-energy transfer solution (u_0 = 1, u'(t_0-) = 0)
   equal the negative inertia of the stiffness matrix; exact u_n = 0 <=> kernel.
   Exact interior node zeros (zero pivots of left-to-right elimination) are
   handled, not skipped: inertia comes from the characteristic polynomial.
B. The linear extension of the trace 1 to 0 over length 2 costs exactly 1/2.
Finite examples only: passing these controls proves nothing in general.
"""
import sys
from fractions import Fraction as F
from itertools import product

def fail(msg):
    print("FAIL:", msg)
    sys.exit(1)

def fmt(v):
    return "[" + ", ".join(map(str, v)) + "]"

def transfer(h, m):
    """Zero-energy solution: linear on each edge, slope jump -m_j u_j at node j."""
    u, s = [F(1)], F(0)  # amplitude 1, slope 0 just left of t_0 (free end)
    for j, e in enumerate(h):
        s -= m[j] * u[j]
        u.append(u[j] + e * s)
    return u

def zeros_open(u):
    """(zeros in the open interval (t_0, t_n), how many sit exactly on nodes)."""
    if any(a == 0 == b for a, b in zip(u, u[1:])):
        fail(f"transfer solution vanishes on a whole edge: {fmt(u)}")
    nodal = sum(x == 0 for x in u[1:-1])
    return sum(a * b < 0 for a, b in zip(u, u[1:])) + nodal, nodal

def stiffness(h, m):
    """Symmetric matrix of Q in the free unknowns u_0..u_{n-1}."""
    n, A = len(h), [[F(0)] * len(h) for _ in h]
    for j in range(n):
        A[j][j] = (1 / h[j - 1] if j else 0) + 1 / h[j] - m[j]
        if j + 1 < n:
            A[j][j + 1] = A[j + 1][j] = -1 / h[j]
    return A

def charpoly(B):
    """Coefficients c_0..c_n of det(xI - B) by Faddeev-LeVerrier, exact."""
    n = len(B)
    c, M = [F(0)] * n + [F(1)], [[F(0)] * n for _ in range(n)]
    for k in range(1, n + 1):  # M_k = B M_{k-1} + c_{n-k+1} I;  c_{n-k} = -tr(B M_k)/k
        M = [[sum((B[i][l] * M[l][j] for l in range(n)), c[n - k + 1] * (i == j))
              for j in range(n)] for i in range(n)]
        c[n - k] = -sum((B[i][l] * M[l][i] for i in range(n) for l in range(n)), F(0)) / k
    return c

def sign_changes(cs):
    s = [x for x in cs if x != 0]
    return sum(a * b < 0 for a, b in zip(s, s[1:]))

def inertia(A):
    """(neg, zero, pos). det(xI + A) = prod(x + lambda_i) is real-rooted, so
    Descartes' rule of signs counts its positive and negative roots exactly."""
    c = charpoly([[-x for x in row] for row in A])
    z = next(k for k, x in enumerate(c) if x != 0)  # multiplicity of eigenvalue 0
    return sign_changes(c[z:]), z, sign_changes([x * (-1) ** k for k, x in enumerate(c[z:])])

# Hand-computed: (h, m, (zeros in (t_0, t_n), u_n == 0)), with transfer values u.
NAMED = [([1], [1], (0, True)),               # u = 1, 0             kernel
         ([1, 1], [0, 0], (0, False)),        # u = 1, 1, 1
         ([1, 1], [1, 0], (1, False)),        # u = 1, 0, -1         node zero
         ([1, 1], [2, 3], (1, True)),         # u = 1, -1, 0         kernel
         ([2, 2, 2], [3, 3, 3], (3, False))]  # u = 1, -5, 19, -71

def sturm_cases():
    """Exhaustive grid for n <= 3, fixed varied patterns for n = 4..8, then NAMED."""
    H, M = (F(1, 2), F(1), F(2)), (F(0), F(1), F(3))
    for n in (1, 2, 3):
        for h, m in product(product(H, repeat=n), product(M, repeat=n)):
            yield list(h), list(m), None
    for n, a in product(range(4, 9), range(8)):
        yield ([F(1 + (a + 3 * i) % 5, 1 + a * i % 3) for i in range(n)],
               [F((a + i * i) % 7, 1 + (a + i) % 2) for i in range(n)], None)
    for h, m, expect in NAMED:
        yield list(map(F, h)), list(map(F, m)), expect

def check_sturm():
    keys = ("zeros=0", "zeros=1", "zeros=2", "zeros>=3",
            "exact zero at an interior node", "exact zero at the Dirichlet end (kernel)")
    tally, bad = dict.fromkeys(keys, 0), []
    for h, m, expect in sturm_cases():
        if min(h) <= 0 or min(m) < 0:
            fail(f"invalid data h={fmt(h)} m={fmt(m)}")
        u = transfer(h, m)
        (zeros, nodal), end0 = zeros_open(u), u[-1] == 0
        neg, ker, pos = inertia(stiffness(h, m))
        if ((neg, ker) != (zeros, end0) or neg + ker + pos != len(h)
                or expect not in (None, (zeros, end0))):
            bad.append(f"h={fmt(h)} m={fmt(m)} u={fmt(u)} inertia={(neg, ker, pos)}")
        for key, hit in zip(keys, (zeros == 0, zeros == 1, zeros == 2, zeros >= 3, nodal, end0)):
            tally[key] += bool(hit)
    print(f"A. Sturm zeros vs exact inertia: {sum(tally[k] for k in keys[:4])} cases "
          f"({len(NAMED)} hand-checked), {len(bad)} mismatches, 0 skipped")
    print("\n".join(f"   {k}: {v}" for k, v in tally.items()))
    if bad:
        fail("Sturm zero count and inertia disagree: " + "; ".join(bad[:3]))
    if any(v == 0 for v in tally.values()):
        fail("empty test class: " + ", ".join(k for k, v in tally.items() if v == 0))

def energy(h, u):
    return sum(((a - b) ** 2 / e for e, a, b in zip(h, u, u[1:])), F(0))

def linear_extension(h):
    """Nodal values of t -> 1 - t/L on the subdivision h of [0, L]."""
    L, t, u = sum(h), F(0), [F(1)]
    for e in h:
        t += e
        u.append(1 - t / L)
    return u

def check_trace():
    price, wrong = F(1, 2), F(1, 4)  # wrong = 1/L^2 instead of 1/L: intentional error
    subs = [list(map(F, h)) for h in ([2], [1, 1], ["1/2", "3/2"], ["1/3", "2/3", 1], ["1/5"] * 10)]
    if any(sum(h) != 2 or min(h) <= 0 for h in subs):
        fail("trace subdivisions need positive lengths summing to 2")
    costs = [energy(h, linear_extension(h)) for h in subs]
    ok, caught = sum(c == price for c in costs), sum(c != wrong for c in costs)
    print(f"B. Linear-extension trace price on length 2: {price} exact on {ok}/{len(subs)} "
          f"subdivisions; intentional wrong price {wrong} rejected on {caught}/{len(subs)}")
    if ok != len(subs):
        fail(f"exact trace price {price} not confirmed; costs {fmt(costs)}")
    if caught != len(subs):
        fail(f"intentional wrong price {wrong} was NOT detected")

if __name__ == "__main__":
    check_sturm()
    check_trace()
    print("PASS: all finite exact controls agree (examples only; this is not a proof).")

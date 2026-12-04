#!/usr/bin/env python3
"""Exact-rational verifier (small controls only) for two reconstructed claims.

C1  Spectral-unrestricted rational Laplace clocks.  Let T >= 0 have a positive
    law whose Laplace transform L(u) = E exp(-uT) = P(u)/Q(u) is rational in
    lowest terms with N = deg Q poles. The poles may be real or complex and may
    repeat. An atom at 0 is allowed (deg P <= N). Then
    SCV(T) = Var(T) / E(T)^2 > 1/(4 N^2).

C2  Rational scalar absolute monotonicity.  Let psi = A/B with
    s = max(deg A, deg B). If psi(z) = e^z + O(z^(p+1)) with p >= 2 and psi is
    absolutely monotonic on [-r, 0], then r = O(s^2 / floor(p/2)).

Reconstructed link, checked exactly on witnesses:
G(x) = psi(r(x - 1)) is the PGF of a count K. Its factorial moments are
E[K]_j = r^j for j <= p, which matches the factorial moments of Poisson(r).
T = E_1 + ... + E_K, with E_i iid Exp(1), has L(u) = G(1/(1+u)) and at most
s poles. For p >= 2, SCV(T) = 2/r. C1 then gives r < 8 N^2 <= 8 s^2.
The floor(p/2) refinement is checked only as the scaling control
r * floor(p/2) < 8 s^2 on witnesses. Its proof and its constant are not
reconstructed here.

Signed controls show that the positivity hypotheses cannot be dropped.
Nothing here proves C1 or C2.  Run: python3 -E -B -O <this file>
"""
import sys
from fractions import Fraction as F
from math import comb, factorial


class VerificationFailure(Exception):
    """Raised when an exact check fails."""


def need(cond, msg):
    if not cond:
        raise VerificationFailure(msg)


# ---- exact polynomials: coefficient lists, lowest degree first ----

def norm(p):
    p = [F(c) for c in p]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p or [F(0)]


def deg(p):
    p = norm(p)
    return -1 if p == [0] else len(p) - 1


def add(p, q):
    n = max(len(p), len(q))
    return norm([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)])


def scale(p, c):
    return norm([c * a for a in p])


def sub(p, q):
    return add(p, scale(q, -1))


def mul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i + j] += a * b
    return norm(out)


def pw(p, n):
    out = [F(1)]
    for _ in range(n):
        out = mul(out, p)
    return out


def divmod_poly(p, q):
    p, q = norm(p), norm(q)
    dq = deg(q)
    need(dq >= 0, "division by the zero polynomial")
    quo = [F(0)] * max(1, len(p) - dq)
    rem = p[:]
    while deg(rem) >= dq:
        dr = deg(rem)
        c = rem[dr] / q[dq]
        quo[dr - dq] = c
        rem = sub(rem, [F(0)] * (dr - dq) + scale(q, c))
    return norm(quo), rem


def exact_div(p, q):
    quo, rem = divmod_poly(p, q)
    need(deg(rem) < 0, "inexact polynomial division")
    return quo


def gcd_poly(p, q):
    p, q = norm(p), norm(q)
    while deg(q) >= 0:
        p, q = q, divmod_poly(p, q)[1]
    need(deg(p) >= 0, "gcd of two zero polynomials")
    return scale(p, 1 / p[deg(p)])


def ev(p, x):
    acc = F(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def compose(p, q):
    out = [F(0)]
    for c in reversed(norm(p)):
        out = add(mul(out, q), [c])
    return out


def series(num, den, n):
    """First n Taylor coefficients at 0 of num/den."""
    num, den = norm(num), norm(den)
    need(den[0] != 0, "series: denominator vanishes at 0")
    out = []
    for k in range(n):
        acc = num[k] if k < len(num) else F(0)
        for i in range(1, min(k, len(den) - 1) + 1):
            acc -= den[i] * out[k - i]
        out.append(acc / den[0])
    return out


def det(M):
    M = [[F(x) for x in row] for row in M]
    n, d = len(M), F(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f:
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d


def solve(M, b):
    n = len(M)
    A = [[F(x) for x in row] + [F(y)] for row, y in zip(M, b)]
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        need(piv is not None, "singular linear system")
        A[c], A[piv] = A[piv], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [A[r][n] for r in range(n)]


def hurwitz(q):
    """True iff every root of q has Re u < 0 (Routh first column all > 0)."""
    q = norm(q)
    n = deg(q)
    need(n >= 0, "hurwitz: zero polynomial")
    if n == 0:
        return True
    c = list(reversed(q))
    if c[0] < 0:
        c = [-x for x in c]
    w = n // 2 + 2
    rows = [(c[0::2] + [F(0)] * w)[:w], (c[1::2] + [F(0)] * w)[:w]]
    for _ in range(n - 1):
        a, b = rows[-2], rows[-1]
        if b[0] <= 0:
            return False
        rows.append([(b[0] * a[k + 1] - a[0] * b[k + 1]) / b[0] for k in range(w - 1)] + [F(0)])
    return all(r[0] > 0 for r in rows[: n + 1])


# ---- Gaussian rationals (re, im) ----

def gmul(z, w):
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])


def ginv(z):
    n = z[0] * z[0] + z[1] * z[1]
    need(n != 0, "inverse of gaussian zero")
    return (z[0] / n, -z[1] / n)


def gpow(z, k):
    out = (F(1), F(0))
    for _ in range(k):
        out = gmul(out, z)
    return out


# ---- combinatorial identities ----

def chebyshev(j):
    t0, t1 = [F(1)], [F(0), F(1)]
    if j == 0:
        return t0
    for _ in range(j - 1):
        t0, t1 = t1, sub(mul([F(0), F(2)], t1), t0)
    return t1


def cos_power_coefs(n):
    """(1 - cos x)^n = sum_j coef[j] cos(j x)."""
    coef = [F(0)] * (n + 1)
    for k in range(n + 1):
        ck = comb(n, k) * (-1) ** k
        for i in range(k + 1):
            coef[abs(k - 2 * i)] += F(ck * comb(k, i), 2 ** k)
    return coef


def lah(n, k):
    if n == 0 and k == 0:
        return 1
    if k < 1 or k > n:
        return 0
    return comb(n - 1, k - 1) * factorial(n) // factorial(k)


def cp_moments(r, J):
    """Raw moments of compound Poisson(r) with Exp(1) jumps: kappa_j = r j!."""
    kap = [F(0)] + [r * factorial(j) for j in range(1, J + 1)]
    m = [F(1)]
    for n in range(1, J + 1):
        m.append(sum((comb(n - 1, k - 1) * kap[k] * m[n - k] for k in range(1, n + 1)), F(0)))
    return m


def pade_exp_neg(j, k):
    """[j/k] Pade approximant of exp(-u), solved from the linear order conditions."""
    n = j + k + 1
    M, rhs = [], []
    for e in range(n):
        row = [F(0)] * n
        if e <= j:
            row[e] = F(1)
        for i in range(1, min(e, k) + 1):
            row[j + i] = -F((-1) ** (e - i), factorial(e - i))
        M.append(row)
        rhs.append(F((-1) ** e, factorial(e)))
    x = solve(M, rhs)
    return norm(x[: j + 1]), norm([F(1)] + x[j + 1:])


def order_matrix(a, b):
    """Order conditions A - B e^z = O(z^(a+b+2)) on type-(a, b) coefficients."""
    n = a + b + 2
    M = []
    for e in range(n):
        row = [F(0)] * n
        if e <= a:
            row[e] = F(1)
        for i in range(0, min(e, b) + 1):
            row[a + 1 + i] = -F(1, factorial(e - i))
        M.append(row)
    return M


# ---- clocks: densities built from certified-nonnegative components ----
# term ("exp", c, k, a): c t^k e^{-a t};  term ("cos", c, a, b): c e^{-a t} cos(b t)

def term_moments(terms, atom, J):
    out = []
    for j in range(J + 1):
        s = F(atom) if j == 0 else F(0)
        for t in terms:
            if t[0] == "exp":
                _, c, k, a = t
                s += c * F(factorial(k + j)) / a ** (k + j + 1)
            else:
                _, c, a, b = t
                s += c * factorial(j) * ginv(gpow((a, -b), j + 1))[0]
        out.append(s)
    return out


def osc_terms(weight, n, omega, a=F(1)):
    """weight * normalised density proportional to e^{-a t} (1 - cos(omega t))^n >= 0."""
    coef = cos_power_coefs(n)
    raw = [("exp", coef[0], 0, a)] + [("cos", coef[j], a, j * omega) for j in range(1, n + 1)]
    mass = term_moments(raw, F(0), 0)[0]
    need(mass > 0 and weight >= 0, "oscillatory component normalisation")
    return [(t[0], t[1] * weight / mass) + t[2:] for t in raw]


def erlang_terms(weight, k, a):
    need(weight >= 0 and k >= 1 and a > 0, "erlang component")
    return [("exp", weight * a ** k / factorial(k - 1), k - 1, a)]


def clock_from_terms(terms, atom=F(0)):
    powers = {}
    for t in terms:
        key = ("exp", t[3]) if t[0] == "exp" else ("cos", t[2], t[3])
        powers[key] = max(powers.get(key, 0), t[2] + 1 if t[0] == "exp" else 1)
    Q = [F(1)]
    for key, e in powers.items():
        base = [key[1], F(1)] if key[0] == "exp" else [key[1] ** 2 + key[2] ** 2, 2 * key[1], F(1)]
        Q = mul(Q, pw(base, e))
    P = scale(Q, atom)
    for t in terms:
        if t[0] == "exp":
            _, c, k, a = t
            num, den = [c * factorial(k)], pw([a, F(1)], k + 1)
        else:
            _, c, a, b = t
            num, den = [c * a, c], [a * a + b * b, 2 * a, F(1)]
        P = add(P, mul(num, exact_div(Q, den)))
    g = gcd_poly(P, Q)
    P, Q = exact_div(P, g), exact_div(Q, g)
    return {"P": scale(P, 1 / Q[0]), "Q": scale(Q, 1 / Q[0]), "terms": terms, "atom": F(atom)}


def lt_moments(P, Q, J):
    c = series(P, Q, J + 1)
    return [(-1) ** j * factorial(j) * c[j] for j in range(J + 1)]


def scv(m):
    need(m[0] == 1 and m[1] != 0, "moments must be normalised with nonzero mean")
    return m[2] / (m[1] * m[1]) - 1


def signed_witnesses(P, Q, m):
    """Exact certificates that P/Q is NOT the Laplace transform of a positive measure."""
    P, Q = norm(P), norm(Q)
    N = deg(Q)
    need(deg(P) <= N, "improper Laplace transform")
    found = []
    atom = P[N] / Q[N] if deg(P) == N else F(0)
    if atom < 0:
        found.append(f"negative atom {atom} at t=0")
    R = sub(P, scale(Q, atom))
    if deg(R) >= 0:
        k = N - 1 - deg(R)
        lead = R[deg(R)] / Q[N]
        if lead < 0:
            found.append(f"density ~ ({lead}) t^{k}/{k}! as t->0+")
    for k in range(1, (len(m) - 1) // 2 + 1):
        for shift in (0, 1):
            d = det([[m[i + j + shift] for j in range(k)] for i in range(k)])
            name = f"Hankel{'[shifted]' if shift else ''} order {k}"
            if d < 0:
                found.append(f"{name} det {d} < 0")
            elif d == 0 and N > 0:
                found.append(f"{name} singular: finite support contradicts non-constant rational L")
    return found


def check_positive_clock(label, clk, budget):
    P, Q = clk["P"], clk["Q"]
    N = deg(Q)
    need(N == budget, f"{label}: {N} poles, budget {budget}")
    need(deg(P) <= N and hurwitz(Q), f"{label}: improper or non-Hurwitz denominator")
    m = lt_moments(P, Q, 6)
    need(m == term_moments(clk["terms"], clk["atom"], 6), f"{label}: series moments != integral moments")
    need(m[0] == 1, f"{label}: total mass != 1")
    wit = signed_witnesses(P, Q, m)
    need(not wit, f"{label}: certified-positive clock produced signed witness {wit}")
    v = scv(m)
    need(v > F(1, 4 * N * N), f"{label}: SCV {v} <= 1/(4N^2)")
    return N, v


def check_signed_control(label, P, Q):
    P, Q = norm(P), norm(Q)
    g = gcd_poly(P, Q)
    P, Q = exact_div(P, g), exact_div(Q, g)
    P, Q = scale(P, 1 / Q[0]), scale(Q, 1 / Q[0])
    N = deg(Q)
    need(N >= 1 and deg(P) <= N and hurwitz(Q), f"{label}: control must be proper with Hurwitz poles")
    m = lt_moments(P, Q, 6)
    need(m[0] == 1, f"{label}: L(0) != 1")
    wit = signed_witnesses(P, Q, m)
    need(wit, f"{label}: no signedness certificate found")
    var = m[2] - m[1] ** 2
    need(var <= 0 or var / m[1] ** 2 <= F(1, 4 * N * N), f"{label}: signed control does not undercut 1/(4N^2)")
    return N, (var / m[1] ** 2 if m[1] else None), wit


# ---- PGF / absolute monotonicity witnesses ----

def taylor_at_one(p, r):
    """G(x) = sum_{j<=p} (r (x-1))^j / j!, i.e. psi = degree-p Taylor polynomial of e^z."""
    G = [F(0)]
    for j in range(p + 1):
        G = add(G, scale(pw([-F(r), F(r)], j), F(1, factorial(j))))
    return G


def pgf_failures(A, B, qs, r, p):
    """Check a sufficient PGF factorization and an exact order-p claim."""
    A, B = norm(A), norm(B)
    bad = []
    if any(c < 0 for c in A):
        bad.append("negative numerator coefficient in the proposed nonnegative-factor certificate")
    prod = [F(1)]
    for q in qs:
        if not 0 <= q < 1:
            bad.append(f"denominator factor 1 - {q} x outside certificate range")
        prod = mul(prod, [F(1), -q])
    if B != norm(prod):
        bad.append("denominator differs from prod(1 - q x)")
    if ev(A, F(1)) != ev(B, F(1)):
        bad.append("G(1) != 1")
    g = series(compose(A, [1, 1]), compose(B, [1, 1]), p + 2)
    fm = [factorial(j) * g[j] for j in range(p + 2)]
    bad += [f"factorial moment {j} = {fm[j]} != r^{j}" for j in range(p + 1) if fm[j] != r ** j]
    if fm[p + 1] == r ** (p + 1):
        bad.append("factorial moment p+1 also matches: order exceeds p")
    ps = series(compose(A, [1, 1 / r]), compose(B, [1, 1 / r]), p + 2)
    bad += [f"psi Taylor coefficient {j} != 1/{j}!" for j in range(p + 1) if ps[j] != F(1, factorial(j))]
    if ps[p + 1] == F(1, factorial(p + 1)):
        bad.append("psi matches e^z beyond order p")
    if p > deg(A) + deg(B):
        bad.append(f"order {p} exceeds root budget deg A + deg B = {deg(A) + deg(B)}")
    return bad


def poissonized(A, B):
    """L(u) = G(1/(1+u)) as P/Q with both sides multiplied by (1+u)^s, reduced."""
    A, B = norm(A), norm(B)
    s = max(deg(A), deg(B))
    P, Q = [F(0)], [F(0)]
    for k, a in enumerate(A):
        P = add(P, scale(pw([1, 1], s - k), a))
    for k, b in enumerate(B):
        Q = add(Q, scale(pw([1, 1], s - k), b))
    g = gcd_poly(P, Q)
    P, Q = exact_div(P, g), exact_div(Q, g)
    return scale(P, 1 / Q[0]), scale(Q, 1 / Q[0]), s


def check_pgf_witness(label, A, B, qs, r, p):
    bad = pgf_failures(A, B, qs, r, p)
    need(not bad, f"{label}: {bad}")
    A, B = norm(A), norm(B)
    s = max(deg(A), deg(B))
    need(min(series(A, B, 40)) >= 0, f"{label}: negative Taylor coefficient of G")
    J = max(p + 1, 6)
    g1 = series(compose(A, [1, 1]), compose(B, [1, 1]), J + 1)
    fm = [factorial(j) * g1[j] for j in range(J + 1)]
    if deg(B) == 0:
        direct = [sum((c * F(factorial(k), factorial(k - j)) for k, c in enumerate(A) if k >= j), F(0)) / B[0]
                  for j in range(J + 1)]
        need(direct == fm, f"{label}: factorial moments from coefficients disagree")
    P, Q, _ = poissonized(A, B)
    N = deg(Q)
    need(1 <= N <= s and deg(P) <= N and hurwitz(Q), f"{label}: Poissonized clock outside pole budget")
    for u in range(2 * s + 2):
        x = F(1, 1 + u)
        need(ev(P, u) * ev(B, x) == ev(Q, u) * ev(A, x), f"{label}: L(u) != G(1/(1+u)) at u={u}")
    m = lt_moments(P, Q, J)
    need(m[0] == 1, f"{label}: clock mass != 1")
    for j in range(1, J + 1):
        need(m[j] == sum((lah(j, k) * fm[k] for k in range(1, j + 1)), F(0)), f"{label}: Lah moment {j}")
    cp = cp_moments(r, p)
    for j in range(p + 1):
        need(m[j] == cp[j], f"{label}: clock moment {j} != compound Poisson moment")
    need(not signed_witnesses(P, Q, m), f"{label}: positive Poissonized clock gave signed witness")
    v = scv(m)
    need(v == 2 / r, f"{label}: SCV(T) = {v} != 2/r")
    need(v > F(1, 4 * N * N) and r < 8 * N * N, f"{label}: C1 chain r < 8 N^2 fails")
    need(r * (p // 2) < 8 * s * s, f"{label}: scaling control r*floor(p/2) < 8 s^2 fails")
    tight = " (root budget tight)" if p == deg(A) + deg(B) else ""
    print(f"    {label:28s} s={s:2d} N={N:2d} p={p} r={r}  r*floor(p/2)/s^2={float(r * (p // 2) / s ** 2):.4f}{tight}")


# ---- tests ----

def test_toolkit_identities():
    p, q = norm([3, -1, 0, 2, 5]), norm([1, F(1, 2), 1])
    quo, rem = divmod_poly(p, q)
    need(add(mul(quo, q), rem) == p and deg(rem) < deg(q), "divmod identity")
    need(gcd_poly(mul([1, 1], [2, 1]), mul([1, 1], [3, 1])) == norm([1, 1]), "gcd identity")
    need(hurwitz(mul([1, 1], [2, 2, 1])), "Routh: (u+1)(u^2+2u+2) is Hurwitz")
    for bad in ([1, -1, 1], [1, 0, 1], [-1, 0, 1], [-1, 1]):
        need(not hurwitz(bad), f"Routh accepted non-Hurwitz {bad}")
    for n in range(6):
        rhs = [F(0)]
        for j, c in enumerate(cos_power_coefs(n)):
            rhs = add(rhs, scale(chebyshev(j), c))
        need(pw([1, -1], n) == rhs, f"(1-cos)^{n} cosine expansion (Chebyshev identity)")
    for n in range(9):
        rising, rhs = [F(1)], [F(0)]
        for i in range(n):
            rising = mul(rising, [i, 1])
        for k in range(n + 1):
            fall = [F(1)]
            for i in range(k):
                fall = mul(fall, [-i, 1])
            rhs = add(rhs, scale(fall, lah(n, k)))
        need(norm(rising) == rhs, f"Lah identity n={n}")
    P, Q = pade_exp_neg(1, 2)
    need(P == norm([1, F(-1, 3)]) and Q == norm([1, F(2, 3), F(1, 6)]), "[1/2] Pade of exp(-u)")


def test_order_root_budget():
    for a in range(8):
        for b in range(8 - a):
            need(det(order_matrix(a, b)) != 0, f"type ({a},{b}) admits order a+b+1")
    print("    no type-(a,b) rational reaches order a+b+1 for a+b <= 7 (nonsingular order systems)")


def test_clock_hand_values():
    c = clock_from_terms(osc_terms(F(1), 1, F(1)))
    N, v = check_positive_clock("osc n=1 w=1", c, 3)
    need(v == F(1, 4) and v < F(1, N), "osc n=1 w=1: SCV 1/4, below Erlang floor 1/3")
    need(c["Q"] == scale(mul([1, 1], [2, 2, 1]), F(1, 2)), "explicit poles -1, -1+-i")
    N, v = check_positive_clock("osc n=2 w=1", clock_from_terms(osc_terms(F(1), 2, F(1))), 5)
    need(v == F(19, 144) and v < F(1, N), "osc n=2 w=1: SCV 19/144, below 1/5")
    c = clock_from_terms(erlang_terms(F(1, 2), 1, F(3)) + osc_terms(F(1, 2), 1, F(1)))
    N, v = check_positive_clock("Exp(3)+osc mixed poles", c, 4)
    need(v == F(45, 49), "mixed clock SCV 45/49")
    need(ev(c["Q"], F(-3)) == 0 and deg(exact_div(c["Q"], [2, 2, 1])) == 2, "mixed real/complex poles")
    c = clock_from_terms(osc_terms(F(1, 2), 1, F(1)), atom=F(1, 2))
    N, v = check_positive_clock("atom 1/2 + osc", c, 3)
    need(v == F(3, 2) and deg(c["P"]) == 3 and c["P"][3] / c["Q"][3] == F(1, 2), "atom control")
    for k in range(1, 6):
        N, v = check_positive_clock(f"Erlang({k})", clock_from_terms(erlang_terms(F(1), k, F(1))), k)
        need(v == F(1, k), f"Erlang({k}) SCV 1/{k}")
    c = clock_from_terms(erlang_terms(F(2, 3), 2, F(1)) + osc_terms(F(1, 3), 2, F(1, 2), a=F(3)))
    N, v = check_positive_clock("Erlang2 + damped osc", c, 7)
    print(f"    hand values ok; Erlang2+damped osc N={N} SCV*N^2={float(v * N * N):.4f}")


def test_clock_family_bound():
    omegas = [F(1, 4), F(1, 2), F(3, 4), F(1), F(3, 2), F(2), F(3)]
    for n in (1, 2, 3):
        best = None
        for w in omegas:
            clk = clock_from_terms(osc_terms(F(1), n, w))
            expected = [F(1), F(1)]
            for j in range(1, n + 1):
                expected = mul(expected, [1 + (j * w) ** 2, 2, 1])
            need(clk["Q"] == scale(expected, 1 / expected[0]), f"osc n={n} w={w}: explicit pole product")
            N, v = check_positive_clock(f"osc n={n} w={w}", clk, 2 * n + 1)
            best = v * N * N if best is None else min(best, v * N * N)
        need(best > F(1, 4), f"osc n={n}: SCV*N^2 <= 1/4")
        print(f"    osc family n={n} N={2 * n + 1}: min SCV*N^2 over grid = {float(best):.4f} > 0.25")


def test_signed_controls():
    cases = [("e^-t(3/2 - t/2)", [1, F(3, 2)], [1, 2, 1]),
             ("e^-t(141/100 - 41t/100)", [1, F(141, 100)], [1, 2, 1])]
    cases += [(f"Pade[{N - 1}/{N}] exp(-u)",) + pade_exp_neg(N - 1, N) for N in (2, 3, 4)]
    cases += [(f"Pade[{N}/{N}] exp(-u)",) + pade_exp_neg(N, N) for N in (1, 2)]
    for label, P, Q in cases:
        N, v, wit = check_signed_control(label, P, Q)
        print(f"    {label:26s} N={N} formal SCV={v}  witness: {wit[0]}")


def test_pgf_witnesses():
    W = [(f"SSP2 polynomial s={s}", [F(1, s)] + [F(0)] * (s - 1) + [F(s - 1, s)], [F(1)], [], F(s - 1), 2)
         for s in range(2, 7)]
    W += [(f"midpoint^{s}", [F(0)] * s + [F(1, 2 ** s)], pw([1, F(-1, 2)], s), [F(1, 2)] * s, F(2 * s), 2)
          for s in range(1, 5)]
    W += [(f"Taylor_{p}(z/{k})^{k}", pw(taylor_at_one(p, F(1)), k), [F(1)], [], F(k), p)
          for p in (3, 4, 5, 6) for k in (1, 2)]
    A4, B4 = [F(1, 9), F(1, 3), F(0), F(2, 9)], [F(1), F(-1, 3)]
    W.append(("rational (3,1) order 4", A4, B4, [F(1, 3)], F(2), 4))
    W.append(("rational (6,2) order 4", mul(A4, A4), mul(B4, B4), [F(1, 3)] * 2, F(4), 4))
    for w in W:
        check_pgf_witness(*w)


def test_pgf_controls():
    r = F(100)
    A = taylor_at_one(2, r)
    bad = pgf_failures(A, [F(1)], [], r, 2)
    need(bad and all(b.startswith("negative") for b in bad), "signed quadratic: only positivity may fail")
    need(r * 1 >= 8 * 2 * 2, "signed quadratic must exceed 8 s^2")
    P, Q, _ = poissonized(A, [F(1)])
    m = lt_moments(P, Q, 6)
    N = deg(Q)
    need(signed_witnesses(P, Q, m), "signed quadratic clock: no signedness certificate")
    need(scv(m) == 2 / r and scv(m) <= F(1, 4 * N * N), "signed quadratic undercuts 1/(4N^2)")
    need(not pgf_failures(taylor_at_one(2, F(1)), [F(1)], [], F(1), 2), "1+z+z^2/2 is AM on [-1,0]")
    need(pgf_failures(taylor_at_one(2, F(11, 10)), [F(1)], [], F(11, 10), 2), "1+z+z^2/2 not AM on [-11/10,0]")
    bad = pgf_failures([F(1, 3), 0, 0, F(2, 3)], [F(1)], [], F(2), 3)
    need(any("factorial moment 3" in b for b in bad), "SSP2 s=3 overclaimed as order 3")
    bad = pgf_failures([0, F(1, 2)], [1, F(-1, 2)], [F(1, 2)], F(2), 3)
    need(any("root budget" in b for b in bad), "midpoint overclaimed beyond root budget")
    r = F(1000)
    A, B = [1 / (1 + r)], [F(1), -r / (1 + r)]
    need(not pgf_failures(A, B, [r / (1 + r)], r, 1), "backward Euler: AM with any radius at p=1")
    P, Q, s = poissonized(A, B)
    v = scv(lt_moments(P, Q, 6))
    need(v == 1 + 2 / r and r >= 8 * s * s, "p=1 escapes the chain: Var(T) != 2r")
    print("    signed, overclaimed-radius, overclaimed-order, root-budget and p=1 controls behave as expected")


def main():
    need(sys.flags.optimize >= 1 and sys.flags.ignore_environment and sys.flags.dont_write_bytecode,
         "run as: python3 -E -B -O <this file>")
    tests = [test_toolkit_identities, test_order_root_budget, test_clock_hand_values,
             test_clock_family_bound, test_signed_controls, test_pgf_witnesses, test_pgf_controls]
    for t in tests:
        print(f"[run] {t.__name__}")
        t()
        print(f"[ok ] {t.__name__}")
    print(f"ALL {len(tests)} TEST GROUPS PASSED (exact rational arithmetic, small controls only)")


if __name__ == "__main__":
    try:
        main()
    except VerificationFailure as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        raise SystemExit(1)

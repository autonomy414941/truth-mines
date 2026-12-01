"""Class colourings for a x + b y = c z.

A class system maps every positive integer n to a class id in range(size). A colouring of the
classes with K colours is valid for all positive integers if no class triple realised by a
solution is monochromatic. This module computes (a superset that is in fact exactly) the set of
realised class triples for:

  ("p", p, m, k):   class(n) = (v_p(n) mod m, unit part of n mod p^k)
  ("r", num, den, q, M): class(n) = floor(log_R n) mod M with R = (num/den)^(1/q) > 1
  products of such systems (class = tuple; realised triples = product of realised sets).
"""
import sys, json, math, itertools
from fractions import Fraction


def vp(n, p):
    n = abs(n); v = 0
    while n % p == 0:
        n //= p; v += 1
    return v


# ---------------------------------------------------------------- p-adic system
def p_size(p, m, k):
    return m * (p ** k - p ** (k - 1))


def p_index(p, m, k):
    P = p ** k
    units = [u for u in range(P) if u % p]
    pos = {u: i for i, u in enumerate(units)}
    return P, units, pos


def p_class(n, p, m, k):
    P, units, pos = p_index(p, m, k)
    v = vp(n, p)
    return (v % m) * len(units) + pos[(n // p ** v) % P]


def p_triples(alpha, p, m, k):
    """Class triples (cls x1, cls x2, cls x3) realised by nonzero p-adic solutions of
    alpha1 x1 + alpha2 x2 + alpha3 x3 = 0.

    Terms T_i = alpha_i x_i have valuations t_i and unit parts w_i. By the ultrametric
    inequality the two smallest t_i agree: t_i1 = t_i2 = t, t_j = t + d, d >= 0, and
    w_i1 + w_i2 = -p^d w_j.  Conversely any units with that relation give a solution after
    scaling by a power of p (classes only see t mod m)."""
    P, units, pos = p_index(p, m, k)
    nu = len(units)
    va = [vp(x, p) for x in alpha]
    ua_inv = [pow((x // p ** v) % P, -1, P) for x, v in zip(alpha, va)]   # floor div keeps sign

    def cls(i, t, w):
        return ((t - va[i]) % m) * nu + pos[w * ua_inv[i] % P]

    out = set()
    for d in range(0, k + m):
        bigs = (2,) if d == 0 else (0, 1, 2)
        for j in bigs:
            i1, i2 = [i for i in range(3) if i != j]
            if d >= k:
                combos = ((w1, (-w1) % P, wj) for w1 in units for wj in units)
            else:
                pd = p ** d
                step = p ** (k - d)

                def gen():
                    for w1 in units:
                        for w2 in units:
                            s = (w1 + w2) % P
                            if s % pd:
                                continue
                            base = (-(s // pd)) % step
                            if base % p == 0:
                                continue          # then v(w1 + w2) > d
                            for e in range(pd):
                                yield w1, w2, (base + step * e) % P
                combos = gen()
            for w1, w2, wj in combos:
                for t in range(m):
                    tr = [None] * 3
                    tr[i1] = cls(i1, t, w1)
                    tr[i2] = cls(i2, t, w2)
                    tr[j] = cls(j, t + d, wj)
                    out.add(tuple(tr))
    return out


# ---------------------------------------------------------------- real (logarithmic) system
def flog(x, num, den, q):
    """floor(log_R x) for a positive Fraction x, R = (num/den)^(1/q): largest e with R^e <= x,
    i.e. (num/den)^e <= x^q."""
    xq = Fraction(x) ** q
    base = Fraction(num, den)
    e = int(math.floor(math.log(float(x)) * q / math.log(num / den)))
    while base ** e > xq:
        e -= 1
    while base ** (e + 1) <= xq:
        e += 1
    return e


def r_class(n, num, den, q, M):
    return flog(Fraction(n), num, den, q) % M


def r_triples(a, b, c, num, den, q, M):
    """Superset of the triples (floor(log_R x) mod M, ..y.., ..z..) over positive real solutions of
    a x + b y = c z. x in [R^i, R^(i+1)), y in [R^j, R^(j+1)) gives
    c z in [a R^i + b R^j, a R^(i+1) + b R^(j+1)), an interval [L, R*L): z lies in cell e or e+1
    with e = floor(log_R(L / c)).  Scaling by R shifts all three cells, so take i = 0 and j = D.
    For |D| large the smaller term no longer changes e (checked exactly), after which the pattern
    is periodic in D."""
    # R^D is irrational in general: handle via exact comparison of q-th powers. Write
    # L/c = (a + b R^D)/c. e = largest integer with R^e <= (a + b R^D)/c.
    # Compare R^e c - b R^D <= a exactly: use high-precision rational bounds on R^D instead.
    from decimal import Decimal, getcontext
    getcontext().prec = 60
    Rdec = (Decimal(num) / Decimal(den)) ** (Decimal(1) / Decimal(q))
    lnR = Rdec.ln()
    eps = Decimal(10) ** -40

    def cells(D):
        val = (Decimal(a) + Decimal(b) * Rdec ** D) / Decimal(c)
        lg = val.ln() / lnR
        lo = int((lg - eps).to_integral_value(rounding="ROUND_FLOOR"))
        hi = int((lg + eps).to_integral_value(rounding="ROUND_FLOOR"))
        return set(range(lo, hi + 2))          # cells e and e+1, widened if lg is near an integer

    out = set()
    # stable range: for D >= Dp, cells(D) - D is constant; for D <= -Dm, cells(D) constant.
    def stable_pos():
        D = 1
        while True:
            if all({e - (D + s) for e in cells(D + s)} == {e - D for e in cells(D)} for s in range(1, 3 * M + 6)):
                return D
            D += 1

    def stable_neg():
        D = -1
        while True:
            if all(cells(D - s) == cells(D) for s in range(1, 3 * M + 6)):
                return D
            D -= 1
    Dp, Dn = stable_pos() + M, stable_neg() - M
    # tail soundness: for D beyond the scanned range the cell set is {f, f+1} with
    # f = floor(log_R(b/c)) + D (resp. floor(log_R(a/c))), also added explicitly below.
    fb = flog(Fraction(b, c), num, den, q)
    fa = flog(Fraction(a, c), num, den, q)
    for D in range(Dn - M, Dp + M + 1):
        es = set(cells(D))
        if D >= Dp:
            es |= {fb + D, fb + D + 1}
        if D <= Dn:
            es |= {fa, fa + 1}
        for e in es:
            for s in range(M):
                out.add((s % M, (D + s) % M, (e + s) % M))
    return out


# ---------------------------------------------------------------- systems, products
def sys_size(S):
    if S[0] == "p":
        return p_size(*S[1:])
    return S[4]


def sys_class(S, n):
    if S[0] == "p":
        return p_class(n, *S[1:])
    return r_class(n, *S[1:])


def sys_triples(S, a, b, c):
    if S[0] == "p":
        return p_triples((a, b, -c), *S[1:])
    return r_triples(a, b, c, *S[1:])


def product_triples(systems, a, b, c):
    """Returns (size, set of triples of combined class ids). Combined id = mixed radix."""
    sizes = [sys_size(S) for S in systems]
    trs = [sorted(sys_triples(S, a, b, c)) for S in systems]
    total = 1
    for s in sizes:
        total *= s
    cur = {(0, 0, 0)}
    for s, T in zip(sizes, trs):
        cur = {(x * s + t[0], y * s + t[1], z * s + t[2]) for (x, y, z) in cur for t in T}
    return total, cur


def combined_class(systems, n):
    cid = 0
    for S in systems:
        cid = cid * sys_size(S) + sys_class(S, n)
    return cid


# ---------------------------------------------------------------- SAT
def colour_classes(size, triples, K=4, conf_budget=None):
    """Returns list of colours per class, None if impossible, or 'unknown'."""
    from pysat.solvers import Cadical153
    if any(x == y == z for x, y, z in triples):
        return None
    var = lambda n, k: n * K + k + 1
    used = sorted({x for t in triples for x in t})
    with Cadical153() as s:
        for n in used:
            s.add_clause([var(n, k) for k in range(K)])
        if used:
            s.add_clause([var(used[0], 0)])
        for t in triples:
            st = sorted(set(t))
            for k in range(K):
                s.add_clause([-var(n, k) for n in st])
        if conf_budget:
            s.conf_budget(conf_budget)
            r = s.solve_limited(expect_interrupt=False)
            if r is None:
                return "unknown"
        else:
            r = s.solve()
        if not r:
            return None
        model = set(l for l in s.get_model() if l > 0)
        col = [0] * size
        for n in used:
            col[n] = next(k for k in range(K) if var(n, k) in model)
        return col


def brute_check(a, b, c, systems, col, N):
    """Check on all solutions with x, y, z <= N. Returns number of solutions checked."""
    cl = [None] + [col[combined_class(systems, n)] for n in range(1, N + 1)]
    cnt = 0
    for x in range(1, N + 1):
        for y in range(1, N + 1):
            s = a * x + b * y
            if s % c == 0:
                z = s // c
                if z > N:
                    break
                cnt += 1
                assert not (cl[x] == cl[y] == cl[z]), (a, b, c, x, y, z)
    return cnt


def brute_triples(a, b, c, systems, N):
    out = set()
    cl = [None] + [combined_class(systems, n) for n in range(1, N * max(1, (a + b) // c + 1) + 1)]
    for x in range(1, N + 1):
        for y in range(1, N + 1):
            s = a * x + b * y
            if s % c == 0:
                out.add((cl[x], cl[y], cl[s // c]))
    return out


if __name__ == "__main__":
    # self-test: exactness of p_triples and soundness of r_triples against brute force
    for (a, b, c) in [(1, 3, 7), (2, 7, 1), (3, 6, 2), (1, 2, 5), (1, 8, 3)]:
        for S in [("p", 2, 3, 2), ("p", 3, 2, 2), ("p", 7, 2, 1), ("p", 3, 4, 1), ("p", 2, 2, 3), ("p", 5, 1, 1)]:
            size, T = product_triples([S], a, b, c)
            Bt = brute_triples(a, b, c, [S], 1500)
            print((a, b, c), S, size, len(T), len(Bt), "subset" if Bt <= T else "UNSOUND", "equal" if Bt == T else "")
        for S in [("r", 2, 1, 1, 4), ("r", 3, 1, 2, 5), ("r", 5, 2, 3, 6)]:
            size, T = product_triples([S], a, b, c)
            Bt = brute_triples(a, b, c, [S], 1500)
            print((a, b, c), S, size, len(T), len(Bt), "subset" if Bt <= T else "UNSOUND", "equal" if Bt == T else "")

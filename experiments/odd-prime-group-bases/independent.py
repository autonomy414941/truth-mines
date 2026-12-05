#!/usr/bin/env python3
"""Exact F5 checks, standard library only. Any failed check raises VerificationError.

Part A, F5[G], G = UT3(F5): psi_k(g) = g^k extended linearly; psi_2 has order 4, so
P = 4^-1 * sum_m 2^-m psi_2^m is the projection onto its eigenvalue-2 space.
Checks: P^2 = P, psi_2 P = 2P, conjugation equivariance, and for grades 1..4 of the
augmentation filtration (Jennings basis u=x-1, v=y-1, w=z-1, weights 1,1,2) the graded
image of P equals the span of initial forms g-1 of group elements in that layer.
Controls: eigenvalue 4 must fail the graded match; weights 1,1,1 must fail the filtration.
Part B, UT6(F5): iterated elementary commutators and six-fold matrix-unit products."""
import sys
from functools import reduce
from itertools import product
from math import comb

P = 5
class VerificationError(Exception):
    pass

def require(cond, msg):
    if not cond:
        raise VerificationError(msg)

def clean(d):
    return {key: c % P for key, c in d.items() if c % P}

# ---------- Part A: (a, b, c) is [[1,a,c],[0,1,b],[0,0,1]] ----------
G = list(product(range(P), repeat=3))
ONE, X, Y, Z = (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)
MONO = G                                   # exponents (i, j, k) of u^i v^j w^k
U_, V_, W_ = (1, 0, 0), (0, 1, 0), (0, 0, 1)
W_TRUE, W_WRONG = (1, 1, 2), (1, 1, 1)

def mul(g, h):
    return (g[0] + h[0]) % P, (g[1] + h[1]) % P, (g[2] + h[2] + g[0] * h[1]) % P

def pw(g, k):
    return reduce(lambda r, _: mul(r, g), range(k), ONE)

def lin(f, vec):
    out = {}
    for g, c in vec.items():
        for h, t in f(g).items():
            out[h] = out.get(h, 0) + c * t
    return clean(out)

def proj(lam):
    def f(g):
        out = {}
        for m in range(4):
            h = pw(g, 2 ** m)
            out[h] = out.get(h, 0) + pow(4, -1, P) * pow(lam, -m, P)
        return clean(out)
    return f

def jcoords(g):  # g = x^a y^b z^e with e = c - ab, and x^a = (1+u)^a etc.
    a, b, c = g
    e = (c - a * b) % P
    return clean({(i, j, k): comb(a, i) * comb(b, j) * comb(e, k)
                  for i in range(a + 1) for j in range(b + 1) for k in range(e + 1)})
JC = {g: jcoords(g) for g in G}

def to_j(vec):
    return lin(lambda g: JC[g], vec)

def mono_vec(m):
    i, j, k = m
    return clean({(a, b, (a * b + e) % P): (-1) ** (i + j + k - a - b - e)
                  * comb(i, a) * comb(j, b) * comb(k, e)
                  for a in range(i + 1) for b in range(j + 1) for e in range(k + 1)})

def weight(W):
    return lambda m: W[0] * m[0] + W[1] * m[1] + W[2] * m[2]

def filtration_ok(W):
    """Right multiplication by u, v, w raises the W-weight of every monomial."""
    wt = weight(W)
    for m in MONO:
        for gen, gw in zip((X, Y, Z), W):
            prod_j = to_j(lin(lambda g: {mul(g, gen): 1, g: -1}, mono_vec(m)))
            if any(wt(n) < wt(m) + gw for n in prod_j):
                return False
    return True

def initial(jv, wt):
    n = min(wt(m) for m in jv)
    return n, {m: c for m, c in jv.items() if wt(m) == n}

def echelon(vecs, order):
    piv = {}
    for v in vecs:
        v = dict(v)
        for col in order:
            c = v.get(col, 0) % P
            if c and col not in piv:
                piv[col] = clean({m: t * pow(c, -1, P) for m, t in v.items()})
                break
            for m, t in (piv[col].items() if c else ()):
                v[m] = (v.get(m, 0) - c * t) % P
    return piv

def rank(vecs):
    return len(echelon(vecs, MONO))

def graded_match(lam, W):
    wt = weight(W)
    piv = echelon([to_j(proj(lam)(g)) for g in G], sorted(MONO, key=wt))
    ok, dims = True, {}
    for n in range(1, 5):
        img = [{m: c for m, c in row.items() if wt(m) == n} for col, row in piv.items() if wt(col) == n]
        grp = [f for g in G if g != ONE for k, f in [initial(to_j({g: 1, ONE: -1}), wt)] if k == n]
        dims[n] = (rank(img), rank(grp))
        ok = ok and rank(img) == rank(grp) == rank(img + grp)
    return ok, len(piv), dims

def part_a():
    wt = weight(W_TRUE)
    require(all(pw(g, P) == ONE for g in G), "exponent is not 5")
    require(all(mul(Z, g) == mul(g, Z) for g in G), "z is not central")
    require(mul(X, Y) == mul(mul(Y, X), Z), "xy != yxz")  # so w = (yx)^-1 (uv - vu) lies in I^2
    require(all(to_j(mono_vec(m)) == {m: 1} for m in MONO), "Jennings coordinates inconsistent")
    # Multiplicative weight filtration with F_1 = I, u, v in I, w in I^2 gives F_n = I^n.
    require(filtration_ok(W_TRUE), "weights 1,1,2 are not multiplicative")
    require(not filtration_ok(W_WRONG), "control: weights 1,1,1 unexpectedly multiplicative")
    P2, sq = proj(2), (lambda g: {pw(g, 2): 1})
    for m in MONO:
        projected = to_j(lin(P2, mono_vec(m)))
        require(all(wt(n) >= wt(m) for n in projected), f"projector lowers filtration at {m}")
    for g in G:
        pg = P2(g)
        require(lin(P2, pg) == pg, f"P not idempotent at {g}")
        require(lin(sq, pg) == clean({h: 2 * c for h, c in pg.items()}), f"not eigenvalue 2 at {g}")
        for h in G:
            conj = lambda k, h=h, hi=pw(h, P - 1): mul(mul(h, k), hi)
            require(P2(conj(g)) == {conj(k): c for k, c in pg.items()}, f"not equivariant at {g}, {h}")
        if g != ONE:  # fast check from actual coordinates
            a, b, c = g
            pred = (1, clean({U_: a, V_: b})) if (a, b) != (0, 0) else (2, {W_: c})
            require(initial(to_j({g: 1, ONE: -1}), wt) == pred, f"initial form of g-1 at {g}")
            require(initial(to_j(pg), wt) == pred, f"initial form of P(g) at {g}")
    ok, dim, dims = graded_match(2, W_TRUE)
    require(dim == 31, f"image dimension {dim}, expected 31 = number of order-5 subgroups")
    require(ok, f"graded image differs from initial forms: {dims}")
    ok4, _, dims4 = graded_match(4, W_TRUE)
    require(not ok4, "control: eigenvalue-4 projection unexpectedly matches")
    print(f"A: P idempotent, equivariant, dim 31; grade dims (image, group) {dims}; control {dims4}")

# ---------- Part B: UT6(F5) ----------
N = 6
I6 = [[int(i == j) for j in range(N)] for i in range(N)]
ZERO = [[0] * N for _ in range(N)]

def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(N)) for j in range(N)] for i in range(N)]

def md(A):
    return [[x % P for x in r] for r in A]

def comb_m(A, B, s=1):
    return [[a + s * b for a, b in zip(r, q)] for r, q in zip(A, B)]

def unit(i, j):
    return [[int((r, s) == (i, j)) for s in range(N)] for r in range(N)]

def inv_u(U):  # (I + n)^-1 = sum (-n)^k, n^6 = 0
    nil, r, t = comb_m(U, I6, -1), I6, I6
    for k in range(1, N):
        t = mm(t, nil)
        r = comb_m(r, t, (-1) ** k)
    return md(r)

def comm(A, B):
    return md(mm(mm(inv_u(A), inv_u(B)), mm(A, B)))

def support(M):
    return {(r, s) for r in range(N) for s in range(N) if (M[r][s] - I6[r][s]) % P}

def part_b():
    cs = [comb_m(I6, unit(0, 1))]
    for k in range(2, N):
        cs.append(comm(cs[-1], comb_m(I6, unit(k - 1, k))))
        require(md(mm(inv_u(cs[-1]), cs[-1])) == I6, "unipotent inverse wrong")
    for k, c in enumerate(cs, 1):
        require(support(c) == {(0, k)}, f"{k}-fold commutator is not I + t*E(1,{k + 1})")
    # Index chains: E_ij E_kl = [j == k] E_il, so depths add, [U_a, U_b] <= U_{a+b}, gamma_k <= U_k.
    units = [(i, j) for i in range(N) for j in range(i + 1, N)]
    for (i, j), (k, l) in product(units, units):
        require(mm(unit(i, j), unit(k, l)) == (unit(i, l) if j == k else ZERO), "unit product rule")
    # A product of L units is 0 or one unit indexed by a chain i0 < ... < iL; count them.
    adj, t = [[int(s > r) for s in range(N)] for r in range(N)], I6
    for L in range(1, 7):
        t = mm(t, adj)
        require(sum(map(sum, t)) == comb(N, L + 1), f"chain count wrong at length {L}")
    mats = [[[(3 * r + 5 * s + q) % 7 + 1 if s > r else 0 for s in range(N)] for r in range(N)]
            for q in range(6)]
    require(reduce(mm, mats[:5])[0][5] != 0, "control: five-fold product unexpectedly zero")
    require(reduce(mm, mats) == ZERO, "six-fold strictly upper product is nonzero")
    require(comm(cs[0], comb_m(I6, unit(2, 3))) == I6, "control: [e12, e34] is not trivial")
    print(f"B: c4 = I + {cs[3][0][4]}*E15 survives modulo the fifth superdiagonal subgroup containing D_5; "
          f"c5 = I + {cs[4][0][5]}*E16 != I; six-fold unit chains: 0")

if __name__ == "__main__":
    try:
        part_a()
        part_b()
    except VerificationError as exc:
        print(f"FAIL: {exc}")
        sys.exit(1)
    print("all checks passed")

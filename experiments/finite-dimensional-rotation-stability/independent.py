#!/usr/bin/env python3
"""Independent exact verifier: Python 3 stdlib only, exact rationals, no asserts.

(i)   Hexagon norm max(|x|,|y|,|x+y|) on R^2: the isometry orbit defect
      sup_{x,y in S} min_{T in Isom} ||Tx - y|| equals 1/2 and the squared
      Banach-Mazur distance to l2^2 equals 4/3.
(ii)  Weighted space = pivot (mass 1) + probability block (+ untouched rest).
      R rotates span{pivot indicator, block constant} by (c, s): it fixes the
      centered coordinates, is a weighted L2 isometry, and R, R^-1 have L1 and
      Linf norms <= 3 (tested for rotations with c >= 0, i.e. |angle| <= pi/2).
(iii) For k >= 2 the even/odd planes {(s + j t)_j}, weights C(2k+1, j), in
      l_{2k}^{k+1} are isometric, but the degree 2k-1 evaluation gradient rows
      w_j (s + j t)^(2k-1) fail row-span inclusion in both directions. Any
      contractive extension of the plane map needs this inclusion. For a direction
      x and its image y, the difference of the two norm powers has a minimum at
      step zero on the plane, so its directional derivative vanishes.
(iv)  Controls: square norm, non-invariant quadratic forms, obtuse rotation,
      k = 1, exponent 2k + 2.
"""
import itertools
import random
import sys
from fractions import Fraction as F
from math import comb

RESULTS = []


def check(sec, name, ok):
    RESULTS.append((sec, name, bool(ok)))


def rank(rows):
    m = [[F(x) for x in r] for r in rows]
    rk = 0
    for c in range(len(m[0]) if m else 0):
        piv = next((i for i in range(rk, len(m)) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for i in range(rk + 1, len(m)):
            if m[i][c] != 0:
                f = m[i][c] / m[rk][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
        rk += 1
    return rk


# ------------------------------------------------------------------ (i) ----
def hexn(v):
    return max(abs(v[0]), abs(v[1]), abs(v[0] + v[1]))


def sqn(v):
    return max(abs(v[0]), abs(v[1]))


HEX = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]  # unit-ball vertices, cyclic
SQ = [(1, 1), (-1, 1), (-1, -1), (1, -1)]


def mul(M, v):  # M = (a, b, c, d) is [[a, b], [c, d]]
    return (M[0] * v[0] + M[1] * v[1], M[2] * v[0] + M[3] * v[1])


def isometries(verts):
    # Isometries fixing 0 are linear (Mazur-Ulam) and permute the ball's vertices;
    # for both balls used here this forces matrix entries in {-1, 0, 1}.
    vs = set(verts)
    return [M for M in itertools.product((-1, 0, 1), repeat=4) if {mul(M, v) for v in verts} == vs]


def sphere(norm, N):  # lattice points on the sphere of radius N
    return [(a, b) for a in range(-N, N + 1) for b in range(-N, N + 1) if norm((a, b)) == N]


def grid_defect(norm, group, N):
    pts = sphere(norm, N)
    worst = 0
    for x in pts:
        orb = {mul(M, x) for M in group}
        for y in pts:
            worst = max(worst, min(norm((o[0] - y[0], o[1] - y[1])) for o in orb))
    return F(worst, N)


def edge_bound(norm, verts, group):
    # Continuum upper bound: an edge-transitive group that also reverses an edge
    # puts every orbit at parameters r and 1 - r on each edge, so each sphere
    # point lies within half an edge length of every orbit.
    edges = [(verts[i], verts[(i + 1) % len(verts)]) for i in range(len(verts))]
    a, b = edges[0]
    trans = {frozenset((mul(M, a), mul(M, b))) for M in group} == {frozenset(e) for e in edges}
    flip = any(mul(M, a) == b and mul(M, b) == a for M in group)
    lens = {norm((q[0] - p[0], q[1] - p[1])) for p, q in edges}
    return F(min(lens), 2) if trans and flip and len(lens) == 1 else None


def qval(q, p):
    return q[0] * p[0] * p[0] + q[1] * p[0] * p[1] + q[2] * p[1] * p[1]


def qratio(q, verts):
    # exact max/min of the quadratic form q over the polygonal unit sphere
    vals = []
    for i, u in enumerate(verts):
        v = verts[(i + 1) % len(verts)]
        A = F(qval(q, (v[0] - u[0], v[1] - u[1])))
        C = F(qval(q, u))
        B = qval(q, v) - A - C  # q(u + s (v - u)) = A s^2 + B s + C
        ss = [F(0), F(1)] + ([-B / (2 * A)] if A != 0 and 0 < -B / (2 * A) < 1 else [])
        vals += [A * s * s + B * s + C for s in ss]
    return max(vals) / min(vals)


def invariant_rows(group):
    # linear equations in (q0, q1, q2) for q(Mv) = q(v), q = q0 x^2 + q1 x y + q2 y^2
    rows = []
    for a, b, c, d in group:
        rows += [(a * a - 1, a * c, c * c), (2 * a * b, a * d + b * c - 1, 2 * c * d),
                 (b * b, b * d, d * d - 1)]
    return rows


def section_i():
    # Squared BM distance = min over positive definite q of max_S q / min_S q.
    # {q : max_S q <= lam min_S q} is convex and Isom-invariant, so group averaging
    # keeps the ratio <= lam; a unique invariant q (up to scale) attains the minimum.
    for sec, name, norm, verts, order, qinv, defect, bm2 in (
            ("i", "hexagon", hexn, HEX, 12, (1, 1, 1), F(1, 2), F(4, 3)),
            ("iv", "square control", sqn, SQ, 8, (1, 0, 1), F(1), F(2))):
        G = isometries(verts)
        dN = [grid_defect(norm, G, N) for N in (6, 18)]
        eb = edge_bound(norm, verts, G)
        rows = invariant_rows(G)
        r = qratio(qinv, verts)
        check(sec, name + ": isometry group order", len(G) == order)
        check(sec, name + ": group preserves the norm",
              all(norm(mul(M, p)) == 7 for M in G for p in sphere(norm, 7)))
        check(sec, name + ": lattice orbit defect at N = 6, 18", dN == [defect, defect])
        check(sec, name + ": continuum orbit defect <= half edge length", eb == defect)
        check(sec, name + ": invariant quadratic forms are the line through q",
              rank(rows) == 2 and all(sum(rw[i] * qinv[i] for i in range(3)) == 0 for rw in rows))
        check(sec, name + ": squared BM distance = max/min of invariant q", r == bm2)
        print(f"(i)   {name}: |Isom| = {len(G)}, lattice defects = {', '.join(map(str, dN))}, "
              f"half edge = {eb}, squared BM = {r}")
    G = isometries(HEX)
    m = (F(1, 2), F(1, 2))
    check("i", "witness: vertex (1,0) vs edge midpoint (1/2,1/2) at orbit distance 1/2",
          min(hexn((o[0] - m[0], o[1] - m[1])) for o in {mul(M, (1, 0)) for M in G}) == F(1, 2))
    rng = random.Random(1)
    tested = below = 0
    while tested < 300:
        a, c = F(rng.randint(1, 40), rng.randint(1, 40)), F(rng.randint(1, 40), rng.randint(1, 40))
        b = F(rng.randint(-80, 80), rng.randint(1, 40))
        if b * b < 4 * a * c:
            tested += 1
            below += qratio((a, b, c), HEX) < F(4, 3)
    check("i", "300 random positive definite forms: max/min >= 4/3", below == 0)
    check("iv", "non-invariant x^2 + y^2 on the hexagon: max/min = 4", qratio((1, 0, 1), HEX) == 4)


# ----------------------------------------------------------------- (ii) ----
def rotation(c, s, wb, nrest):
    # (Rf)(pivot) = c f(p) - s m(f); (Rf)(b) = f(b) + s f(p) + (c - 1) m(f); m = block mean
    n = len(wb)
    R = [[F(int(i == j)) for j in range(1 + n + nrest)] for i in range(1 + n + nrest)]
    R[0][0] = F(c)
    for i in range(n):
        R[0][1 + i] = -s * wb[i]
        R[1 + i][0] = F(s)
        for j in range(n):
            R[1 + i][1 + j] += (c - 1) * wb[j]
    return R


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]


def matvec(A, v):
    return [sum(a * x for a, x in zip(row, v)) for row in A]


def is_isometry(R, w):  # R^T W R = W
    N = len(w)
    return all(sum(w[k] * R[k][i] * R[k][j] for k in range(N)) == (w[i] if i == j else 0)
               for i in range(N) for j in range(N))


def ninf(R):
    return max(sum(abs(x) for x in row) for row in R)


def n1(R, w):
    return max(sum(w[i] * abs(R[i][j]) for i in range(len(w))) / w[j] for j in range(len(w)))


def section_ii():
    rots = [(F(0), F(1)), (F(1), F(0))] + [(F(a, h), F(b, h)) for a, b, h in (
        (3, 4, 5), (4, 3, 5), (5, 12, 13), (12, 5, 13), (8, 15, 17), (20, 21, 29))]
    rots += [(c, -s) for c, s in rots if s]
    rng = random.Random(2)
    blocks = [[F(1)], [F(1, 1000), F(999, 1000)], [F(1, 1000), F(1, 1000), F(499, 500)]]
    for n in range(2, 7):
        ints = [rng.randint(1, 50) for _ in range(n)]
        blocks.append([F(x, sum(ints)) for x in ints])
    rests = [[], [F(2, 7)], [F(5), F(1, 3)]]
    check("ii", "rotations are unit and blocks are probability vectors",
          all(c * c + s * s == 1 for c, s in rots) and all(sum(b) == 1 and min(b) > 0 for b in blocks))
    worst = F(0)
    for (c, s), (bi, wb) in itertools.product(rots, enumerate(blocks)):
        wr = rests[bi % 3]
        w = [F(1)] + wb + wr
        n, N = len(wb), len(w)
        R, Ri = rotation(c, s, wb, len(wr)), rotation(c, -s, wb, len(wr))
        I = [[F(int(i == j)) for j in range(N)] for i in range(N)]
        tag = f"c={c}, s={s}, block {bi}: "
        check("ii", tag + "weighted L2 isometry", is_isometry(R, w))
        check("ii", tag + "R(-angle) inverts R", matmul(Ri, R) == I)
        ep, one = I[0], [F(int(1 <= i <= n)) for i in range(N)]
        check("ii", tag + "rotates pivot and block constant",
              matvec(R, ep) == [c * x + s * y for x, y in zip(ep, one)]
              and matvec(R, one) == [-s * x + c * y for x, y in zip(ep, one)])
        # centered coordinates: block values minus block mean, and the rest values
        C = [[F(int(j == 1 + i)) - (wb[j - 1] if 1 <= j <= n else 0) for j in range(N)]
             for i in range(n)] + I[1 + n:]
        cen = [[wb[i] if j == 1 else -wb[0] if j == 1 + i else F(0) for j in range(N)]
               for i in range(1, n)] + I[1 + n:]
        check("ii", tag + "centered coordinates invariant, centered vectors fixed",
              matmul(C, R) == C and rank(cen) == N - 2
              and all(v[0] == 0 and sum(wb[i] * v[1 + i] for i in range(n)) == 0 for v in cen)
              and all(matvec(R, v) == v for v in cen))
        norms = (ninf(R), n1(R, w), ninf(Ri), n1(Ri, w))
        worst = max(worst, *norms)
        check("ii", tag + "L1 and Linf norms of R and R^-1 are <= 3", max(norms) <= 3)
        check("ii", tag + "L1 norm of R = Linf norm of R^-1", norms[1] == norms[2] and norms[3] == norms[0])
        if c == 0:
            check("ii", tag + "quarter turn: Linf = 3 - 2 min block weight", norms[0] == 3 - 2 * min(wb))
    wb = [F(1, 100), F(99, 100)]
    R = rotation(F(-3, 5), F(4, 5), wb, 0)
    check("iv", "obtuse rotation c=-3/5 is still a weighted L2 isometry", is_isometry(R, [F(1)] + wb))
    check("iv", "obtuse rotation c=-3/5: Linf = 421/125 > 3", ninf(R) == F(421, 125))
    print(f"(ii)  {len(rots)} rotations x {len(blocks)} blocks: max endpoint norm = {worst} (<= 3); "
          f"obtuse control Linf = {ninf(R)}")


# ---------------------------------------------------------------- (iii) ----
def pw(w, S, s, t, e):
    return sum(w[j] * (s + j * t) ** e for j in S)


def grad_rows(w, S, p):  # row j: coefficients of w_j (s + j t)^(p-1) in s^(p-1-i) t^i
    return [[w[j] * comb(p - 1, i) * j ** i for i in range(p)] for j in S]


def section_iii():
    rng = random.Random(3)
    samples = [(1, 0), (0, 1), (1, 1), (2, -1), (3, -5), (-7, 2)]
    for k in range(1, 7):
        n, p = 2 * k + 1, 2 * k
        w = [comb(n, j) for j in range(n + 1)]
        E, O = list(range(0, n + 1, 2)), list(range(1, n + 1, 2))
        sec, tag = ("iv" if k == 1 else "iii"), f"k={k}: "
        iso = all(sum(w[j] * j ** i for j in E) == sum(w[j] * j ** i for j in O) for i in range(p + 1))
        check(sec, tag + "planes are 2-dim in R^(k+1)", len(E) == len(O) == k + 1
              and rank([[1, j] for j in E]) == rank([[1, j] for j in O]) == 2)
        check(sec, tag + "moments agree to degree 2k (2k-norms equal as polynomials)", iso)
        check(sec, tag + "2k-norms agree at sample points",
              all(pw(w, E, s, t, p) == pw(w, O, s, t, p) for s, t in samples))
        check("iv", tag + "(2k+2)-norms differ at (s,t) = (0,1)", pw(w, E, 0, 1, p + 2) != pw(w, O, 0, 1, p + 2))
        GE, GO = grad_rows(w, E, p), grad_rows(w, O, p)
        rep = True
        for _ in range(3):
            s, t = rng.randint(-9, 9), rng.randint(-9, 9)
            x = [rng.randint(-9, 9) for _ in E]
            lhs = sum(xi * w[j] * (s + j * t) ** (p - 1) for xi, j in zip(x, E))
            coef = [sum(xi * row[i] for xi, row in zip(x, GE)) for i in range(p)]
            rep = rep and lhs == sum(coef[i] * s ** (p - 1 - i) * t ** i for i in range(p))
        check(sec, tag + "gradient rows give the derivative forms", rep)
        rE, rO, rA = rank(GE), rank(GO), rank(GE + GO)
        if k == 1:
            check("iv", tag + "row spans coincide (inclusion holds)", rE == rO == rA == 2)
        else:
            check("iii", tag + "ranks even/odd/joint = k+1/k+1/2k", (rE, rO, rA) == (k + 1, k + 1, 2 * k))
            check("iii", tag + "even row j=0 lies outside the odd row span", rank(GO + [GE[0]]) == rO + 1)
            check("iii", tag + "odd row j=1 lies outside the even row span", rank(GE + [GO[0]]) == rE + 1)
        print(f"(iii) k={k}: 2k-norms equal = {iso}, ranks even/odd/joint = {rE}/{rO}/{rA}, "
              f"inclusions even->odd / odd->even = {rA == rO}/{rA == rE}")


def main():
    for sec, fn in (("i", section_i), ("ii", section_ii), ("iii", section_iii)):
        try:
            fn()
        except Exception as exc:  # count as failure instead of aborting
            check(sec, f"raised {type(exc).__name__}: {exc}", False)
    for sec in ("i", "ii", "iii", "iv"):
        rs = [ok for s, _, ok in RESULTS if s == sec]
        print(f"section {sec}: {sum(rs)}/{len(rs)} passed")
    bad = [(s, nm) for s, nm, ok in RESULTS if not ok]
    for s, nm in bad:
        print(f"FAIL [{s}] {nm}")
    print(f"TOTAL: {len(RESULTS) - len(bad)}/{len(RESULTS)} passed, {len(bad)} failed")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

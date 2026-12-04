"""Numerical search for realizations and inscribed realizations of simplicial 3-spheres.

A realization puts vertex i at p_i in R^4. For every facet F and vertex v outside F, the value
s_F * det[1 p_F; 1 p_v] must be positive, where the signs s_F come from a coherent orientation of the
sphere. The search maximizes the smallest of these values ("the margin") in one of two settings:

* free: every point stays in the box [-1, 1]^4;
* sphere: every point stays on the unit sphere S^3.

Nothing here is trusted: every configuration found is checked again with exact arithmetic by verify.py.
"""
import itertools
import re

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack


def read_facets(path):
    """Facets written as bracketed vertex lists, such as [0 1 4 8]."""
    with open(path) as f:
        return [tuple(sorted(int(x) for x in m.split())) for m in re.findall(r"\[([0-9 ]+)\]", f.read())]


def permutation_sign(seq):
    s = 1
    for i, j in itertools.combinations(range(len(seq)), 2):
        if seq[i] > seq[j]:
            s = -s
    return s


def orientation_signs(facets):
    """Signs s_F such that s_F * det[1 p_F; 1 p_v] has the same sign for all facets F and all v outside F."""
    sign = {0: 1}
    stack = [0]
    while stack:
        i = stack.pop()
        F = facets[i]
        for j, G in enumerate(facets):
            R = set(F) & set(G)
            if len(R) != 3:
                continue
            (x,) = set(F) - R
            (y,) = set(G) - R
            r = sorted(R)
            e1 = permutation_sign([F.index(u) for u in r + [x]])
            e2 = permutation_sign([G.index(u) for u in r + [y]])
            s = -e1 * e2 * sign[i]
            if j in sign:
                if sign[j] != s:
                    raise ValueError("the facets are not coherently orientable")
            else:
                sign[j] = s
                stack.append(j)
    if len(sign) != len(facets):
        raise ValueError("the facet graph is not connected")
    return [sign[i] for i in range(len(facets))]


ROWS_WITHOUT = [[r for r in range(5) if r != k] for k in range(5)]


class Sphere:
    def __init__(self, facets):
        self.facets = [tuple(sorted(F)) for F in facets]
        self.n = 1 + max(max(F) for F in self.facets)
        signs = orientation_signs(self.facets)
        idx, sg = [], []
        for F, s in zip(self.facets, signs):
            for v in range(self.n):
                if v not in F:
                    idx.append(F + (v,))
                    sg.append(s)
        self.idx = np.array(idx)
        self.sign = np.array(sg, dtype=float)
        self.of_vertex = [np.nonzero((self.idx == k).any(axis=1))[0] for k in range(self.n)]

    def matrices(self, P):
        H = np.hstack([np.ones((self.n, 1)), P])
        return H[self.idx]

    def values(self, P):
        return self.sign * np.linalg.det(self.matrices(P))

    def robust_values(self, P):
        return self.values(P) / np.abs(self.gradients(P)).sum(axis=(1, 2))

    def gradients(self, P):
        """G[c, r, j] = derivative of value c by coordinate j of the point in row r of condition c."""
        M = self.matrices(P)
        G = np.empty((len(self.idx), 5, 4))
        for r in range(5):
            for col in range(1, 5):
                minor = M[:, ROWS_WITHOUT[r]][:, :, ROWS_WITHOUT[col]]
                G[:, r, col - 1] = (-1) ** (r + col) * np.linalg.det(minor)
        return self.sign[:, None, None] * G

    def affine_in_vertex(self, P, k, placed):
        """Rows (b, a) with value = b + a.x for the conditions that involve k and only placed vertices."""
        cs = [c for c in self.of_vertex[k] if all(u == k or placed[u] for u in self.idx[c])]
        if not cs:
            return np.zeros(0), np.zeros((0, 4))
        cs = np.array(cs)
        M = self.matrices(P)[cs]
        rows = (self.idx[cs] == k).argmax(axis=1)
        b = np.empty(len(cs))
        a = np.empty((len(cs), 4))
        for i, r in enumerate(rows):
            others = M[i][ROWS_WITHOUT[r]]
            for col in range(5):
                a_col = (-1) ** (r + col) * np.linalg.det(others[:, ROWS_WITHOUT[col]])
                if col == 0:
                    b[i] = a_col
                else:
                    a[i, col - 1] = a_col
        s = self.sign[cs]
        return s * b, s[:, None] * a


def max_margin_lp(b, a, bounds, extra_ub=None):
    """Maximize t subject to b + a.x >= t and optional rows (A, c) meaning A x <= c."""
    A_ub = [np.hstack([-a, np.ones((len(b), 1))])]
    b_ub = [b]
    if extra_ub is not None:
        A, c = extra_ub
        A_ub.append(np.hstack([A, np.zeros((len(c), 1))]))
        b_ub.append(c)
    res = linprog(np.r_[np.zeros(4), -1.0], A_ub=np.vstack(A_ub), b_ub=np.concatenate(b_ub),
                  bounds=list(bounds) + [(None, None)], method="highs")
    if res.status != 0:
        return None
    return res.x[:4]


def best_in_box(b, a, rng):
    if len(b) == 0:
        return rng.uniform(-1, 1, size=4)
    x = max_margin_lp(b, a, [(-1, 1)] * 4)
    return rng.uniform(-1, 1, size=4) if x is None else x


def margin(b, a, x):
    return np.min(b + a @ x) if len(b) else np.inf


def best_on_sphere(b, a, start, rng, rounds=12):
    """A point x on S^3 with large min(b + a.x).

    The best point of the ball is found with cutting planes; for a unit vector u, the best point of the
    half-space u.x >= 1 lies outside the ball, so the segment between the two crosses the sphere at a point
    whose value is at least the smaller of the two optima. Taking the crossing as the next u never lowers the
    value, and the optimum on the sphere is a fixed point of this step.
    """
    if len(b) == 0:
        x = rng.normal(size=4)
        return x / np.linalg.norm(x)
    cuts = [start]
    x_in = None
    for _ in range(40):
        x = max_margin_lp(b, a, [(-1, 1)] * 4, (np.array(cuts), np.ones(len(cuts))))
        if x is None:
            break
        x_in = x
        nx = np.linalg.norm(x)
        if nx <= 1 + 1e-12:
            break
        cuts.append(x / nx)
    best, best_val = start, margin(b, a, start)
    if x_in is None:
        return best
    u = start
    for _ in range(rounds):
        x_out = max_margin_lp(b, a, [(-2, 2)] * 4, (-u[None, :], -np.ones(1)))
        if x_out is None:
            break
        d = x_out - x_in
        # |x_in + lam d| = 1 with |x_in| <= 1 <= |x_out|
        qa, qb, qc = d @ d, 2 * x_in @ d, x_in @ x_in - 1
        if qa < 1e-30:
            break
        lam = (-qb + np.sqrt(max(qb * qb - 4 * qa * qc, 0.0))) / (2 * qa)
        y = x_in + lam * d
        y /= np.linalg.norm(y)
        val = margin(b, a, y)
        if val > best_val + 1e-15:
            best, best_val, u = y, val, y
        else:
            break
    return best


class Search:
    def __init__(self, sphere, mode, rng):
        self.S, self.mode, self.rng = sphere, mode, rng

    def random_point(self):
        if self.mode == "sphere":
            x = self.rng.normal(size=4)
            return x / np.linalg.norm(x)
        return self.rng.uniform(-1, 1, size=4)

    def place_vertex(self, P, k, placed, normalize=False):
        b, a = self.S.affine_in_vertex(P, k, placed)
        if normalize and len(b):
            scale = np.linalg.norm(a, axis=1) + 1e-300
            b, a = b / scale, a / scale[:, None]
        if self.mode == "sphere":
            start = P[k] if placed[k] else self.random_point()
            x = best_on_sphere(b, a, start, self.rng)
        else:
            x = best_in_box(b, a, self.rng)
            m = margin(b, a, x)
            if normalize and len(b) and m > 0:
                # a random point of the region where the margin is at least half the best one
                w = self.rng.normal(size=4)
                res = linprog(np.r_[-w, 0.0], A_ub=np.hstack([-a, np.zeros((len(b), 1))]), b_ub=b - m / 2,
                              bounds=[(-1, 1)] * 4 + [(0, 0)], method="highs")
                if res.status == 0:
                    lam = self.rng.uniform(0.2, 0.8)
                    x = lam * x + (1 - lam) * res.x[:4]
        return x, margin(b, a, x)

    def first_simplex(self):
        """Indices of a facet and a vertex outside it, placed at random so that all their conditions hold."""
        S = self.S
        c = self.rng.integers(len(S.idx))
        first = list(S.idx[c])
        P = np.zeros((S.n, 4))
        placed = np.zeros(S.n, dtype=bool)
        placed[first] = True
        inside = placed[S.idx].all(axis=1)
        for _ in range(100):
            for k in first:
                P[k] = self.random_point()
            v = S.values(P)[inside]
            if (v < 0).all():
                P[:, 0] = -P[:, 0]
                v = -v
            if (v > 0).all():
                return P, placed, first
        return None, placed, first

    def incremental(self, threshold=1e-9):
        """Place the vertices one at a time; stop when the next vertex has no room. Returns (P, depth)."""
        P, placed, first = self.first_simplex()
        if P is None:
            return None, 0
        rest = [k for k in self.rng.permutation(self.S.n) if k not in first]
        for depth, k in enumerate(rest, start=5):
            x, m = self.place_vertex(P, k, placed, normalize=True)
            if m <= threshold:
                return None, depth
            P[k] = x
            placed[k] = True
        return P, self.S.n

    def coordinate_sweep(self, P):
        """Move each vertex in turn to its best position; the global margin never decreases."""
        placed = np.ones(self.S.n, dtype=bool)
        for k in self.rng.permutation(self.S.n):
            b, a = self.S.affine_in_vertex(P, k, placed)
            old = margin(b, a, P[k])
            x, m = self.place_vertex(P, k, placed)
            if m > old:
                P[k] = x
        return P

    def objective(self, P, robust):
        if robust:
            return self.S.robust_values(P).min()
        return self.S.values(P).min()

    def slp(self, P, steps=60, rho=0.05, robust=False):
        """Sequential linear programming on all coordinates at once, with a box trust region.

        With robust=True the margin of a condition is its value divided by the sum of the absolute values of
        its gradient, which bounds how far the points can be moved (in the max norm) before it changes sign
        to first order; this is the quantity that matters when the coordinates are rounded.
        """
        S, n = self.S, self.S.n
        cur = self.objective(P, robust)
        C = len(S.idx)
        rows = np.repeat(np.arange(C), 21)
        for _ in range(steps):
            v, G = S.values(P), S.gradients(P)
            cols = np.concatenate([(4 * S.idx[:, :, None] + np.arange(4)).reshape(C, 20),
                                   np.full((C, 1), 4 * n)], axis=1).ravel()
            w = np.abs(G).sum(axis=(1, 2)) if robust else np.ones(C)
            data = np.concatenate([-G.reshape(C, 20), w[:, None]], axis=1).ravel()
            A_ub = csr_matrix((data, (rows, cols)), shape=(C, 4 * n + 1))
            lo = np.full(4 * n, -rho)
            hi = np.full(4 * n, rho)
            A_eq = b_eq = None
            if self.mode == "free":
                lo = np.maximum(lo, -1 - P.ravel())
                hi = np.minimum(hi, 1 - P.ravel())
            else:
                er = np.repeat(np.arange(n), 4)
                A_eq = csr_matrix((P.ravel(), (er, np.arange(4 * n))), shape=(n, 4 * n + 1))
                b_eq = np.zeros(n)
            res = linprog(np.r_[np.zeros(4 * n), -1.0], A_ub=A_ub, b_ub=v, A_eq=A_eq, b_eq=b_eq,
                          bounds=list(zip(lo, hi)) + [(None, None)], method="highs")
            if res.status != 0:
                rho /= 2
                continue
            Q = P + res.x[:4 * n].reshape(n, 4)
            if self.mode == "sphere":
                Q /= np.linalg.norm(Q, axis=1, keepdims=True)
            else:
                Q = np.clip(Q, -1, 1)
            new = self.objective(Q, robust)
            if new > cur:
                P, cur = Q, new
                rho = min(rho * 1.5, 0.5)
            else:
                rho /= 2
            if rho < 1e-9:
                break
        return P

    def to_sphere(self, P, steps=2000, rho=0.02, keep=0.5, floor=0.5):
        """Deform a realization towards the unit sphere without leaving the realization space.

        Each step solves a linear program in the displacements D: minimize sum_i | |p_i|^2 - 1 + 2 p_i.D_i |
        subject to every value staying at least `keep` times its current value, and at least `floor` times the
        starting margin, to first order, within a box trust region. A step is kept only if the true margin stays
        above half that floor and the true deviation decreases.
        Returns the configuration and its largest | |p_i| - 1 |.
        """
        S, n = self.S, self.S.n
        C = len(S.idx)

        def deviation(X):
            return np.abs(np.sum(X * X, axis=1) - 1).sum()

        cur = deviation(P)
        least = floor * S.values(P).min()
        rows = np.repeat(np.arange(C), 20)
        cols = (4 * S.idx[:, :, None] + np.arange(4)).reshape(C, 20).ravel()
        for _ in range(steps):
            v, G = S.values(P), S.gradients(P)
            A_c = csr_matrix((-G.reshape(C, 20).ravel(), (rows, cols)), shape=(C, 5 * n))
            r = np.sum(P * P, axis=1) - 1
            # s_i >= +-(r_i + 2 p_i.D_i)
            er = np.repeat(np.arange(n), 4)
            lin = csr_matrix((2 * P.ravel(), (er, np.arange(4 * n))), shape=(n, 5 * n))
            sl = csr_matrix((np.ones(n), (np.arange(n), 4 * n + np.arange(n))), shape=(n, 5 * n))
            A_ub = vstack([A_c, lin - sl, -lin - sl])
            b_ub = np.concatenate([v - np.maximum(keep * v, least), -r, r])
            res = linprog(np.r_[np.zeros(4 * n), np.ones(n)], A_ub=A_ub, b_ub=b_ub,
                          bounds=[(-rho, rho)] * (4 * n) + [(0, None)] * n, method="highs")
            if res.status != 0:
                rho /= 2
            else:
                Q = P + res.x[:4 * n].reshape(n, 4)
                new = deviation(Q)
                if S.values(Q).min() > least / 2 and new < cur:
                    P, cur = Q, new
                    rho = min(rho * 1.5, 0.2)
                else:
                    rho /= 2
            if rho < 1e-10 or cur < 1e-13:
                break
        return P, np.abs(np.linalg.norm(P, axis=1) - 1).max()

    def improve(self, P, rounds=30, patience=4):
        best = self.S.values(P).min()
        stale = 0
        for _ in range(rounds):
            P = self.coordinate_sweep(P)
            P = self.slp(P)
            m = self.S.values(P).min()
            if m - best > max(1e-12, 1e-3 * abs(best)):
                stale = 0
            else:
                stale += 1
            best = max(best, m)
            if stale >= patience:
                break
        return P, best

"""A moment lift for all oriented chains of three faces at a vertex."""

import boxstar as b
import detours as dt
from boxstar import (
    tau,
    cache,
    reps,
    origin,
    move,
    tiles,
    upper,
    lower,
    lin,
    mat,
    Form,
    dropcols,
    signed,
    flip,
)
from pivotpath import Pivot
from itertools import permutations, combinations, product


def par(p, q, r):
    return (-1 if p > q else 1) * (-1 if p > r else 1) * (-1 if q > r else 1)


@cache
def tag(x, p, q, r):
    label = None
    val = 0
    for y, i, j, k, u, v, w in zip(
        b.orbit(x), b.orbit(p), b.orbit(q), b.orbit(r), flip(p), flip(q), flip(r)
    ):
        key = (y, *sorted((i, j, k)))
        t = u * v * w * par(i, j, k)
        if label is None or key < label:
            label = key
            val = t
        elif key == label and t != val:
            val = 0
    return label, val


@cache
def legs(x, p):
    return tuple(move(x, j, 2 * (p[j] - x[j])) for j in tau(p))


@cache
def path3(x, p, q, r):
    # Choose middle face i and neighboring faces j,k. Reverse orders give the same identity.
    for i, j, k in ((q, p, r), (p, r, q), (r, q, p)):
        a, c = legs(x, i)
        for left, right in [(j, k), (k, j)]:
            L = legs(x, left)
            R = legs(x, right)
            if a not in L or c not in R:
                continue
            l = 1 if a == L[1] else -1
            h = 1 if c == R[0] else -1
            points = (left, i, right)
            faces = []
            for t, s in zip(points, (l, 1, h)):
                v, w = legs(x, t)
                faces.extend(
                    [
                        x,
                        v if s == 1 else w,
                        tuple(2 * y - z for y, z in zip(t, x)),
                        w if s == 1 else v,
                    ]
                )
            word = dt.circuit(tuple(faces))
            if len(word) not in (6, 8):
                raise ValueError(points)
            return points, (l, 1, h), word
    return None


class Three(Pivot):
    def det(self, x, p, q, r):
        if p == q or p == r or q == r:
            return Form()
        return par(p, q, r) * self.detorder(x, *sorted((p, q, r)))

    @cache
    def detorder(self, x, p, q, r):
        T = path3(x, p, q, r)
        if T is None:
            t, h = tag(x, p, q, r)
            return h * self.variable(("tx", t), -1, 1) if h else Form()
        P, m, w = T
        a = (
            1
            - sum(self.s(z) for z in P)
            + sum(self.a(y, z) for y, z in combinations(P, 2))
            - self.third(*P)
        )
        for h in range(3):
            i, j, k = P[h], P[h - 2], P[h - 1]
            a -= m[h - 2] * m[h - 1] * (self.v(j, k) - self.sv(i, j, k))
        return par(*P) * m[0] * m[2] * (a - self.real(w))

    def add3(self, x, mode):
        W = sorted(tiles(x))
        e8 = upper(x)
        R = []
        for e in e8:
            T = upper(e)
            R.append({W.index(p) + 1: signed(p, e) for p in T})
        V = dropcols(R, W)
        if self.lhw[0] and origin not in W:
            raise ValueError(x)
        if mode >= 2:
            for e in e8:
                for i, j in combinations(W, 2):
                    self.zero(
                        sum(signed(p, e) * self.det(x, p, i, j) for p in upper(e))
                    )
        P = [origin] if mode < 3 else []
        if mode >= 3:
            used = set()
            for p in W:
                key = min(zip(b.orbit(x), b.orbit(p)))
                if key in used:
                    continue
                used.add(key)
                P.append(p)
        for r in P:
            for e in e8:
                for i in W:
                    self.zero(sum(signed(p, e) * self.sv(r, p, i) for p in upper(e)))
                    if mode == 1:
                        self.zero(
                            sum(signed(p, e) * self.det(x, r, p, i) for p in upper(e))
                        )
            self.lift(x, V, r, mode)
        return self

    def lift(self, x, V, r, mode):
        # columns 1, v_i and (1-P_r)v_i.
        def g(i, j):
            if i == None or j == None:
                return lin(int(i == j))
            return self.v(i, j)

        def z(i, j):
            if i == None:
                return self.v(j, r)
            return self.sv(r, i, j) - self.det(x, r, j, i)

        A = [None] + V
        G = mat(A, g)
        B = [[z(i, j) for j in V] for i in A]
        S = mat(V, lambda i, j: self.sv(r, i, j))
        C = [a + t for a, t in zip(G, B)]
        C += [[a[j] for a in B] + [2 * x for x in y] for j, y in enumerate(S)]
        self.psd(C)
        l, h, w = self.lhw
        if r != origin or not l:
            self.price(mat(V, self.v), S)
        else:
            for y in [1, -1]:
                self.psd(
                    mat(
                        V,
                        lambda i, j: (
                            w * self.sv(r, i, j) - l * self.v(i, j)
                            if y == 1
                            else h * self.v(i, j) - w * self.sv(r, i, j)
                        ),
                    )
                )
        return C

    def master(self, *args):
        self.build(*args[:-1])
        for x in reps([x for t in lower(origin) for x in lower(t)]):
            self.add3(x, args[-1])
        return self


if __name__ == "__main__":
    from starfind import log, solve, compress
    import sys

    for name in sys.argv[1:]:
        Q = Three().master(*map(int, name.split(",")))
        pr = Q.package()
        log(name, len(pr[1]), len(pr[2]), len(pr[3]), len(pr[4]))
        y, H, ans = solve(*pr)
        lb, pack = compress(pr, y, H)
        open("triple" + name + ".xz", "wb").write(pack)

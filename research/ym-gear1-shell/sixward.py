"""A condition on every edge of the six-link circuits of the one-shell."""

from satellite import *
from boxstar import move, center, J


def squarewith(p, g, h):
    u = dt.axis(g, h)
    (v,) = [j for j in tau(p) if j != u]
    k = 2 * (p[v] - g[v])
    return (g, move(g, v, k), move(h, v, k), h)


def six(y):
    if len(tau(y)) == 1:
        a, h = lower(y)
        for p, q in combinations(upper(y), 2):
            yield dt.circuit(squarewith(p, a, h)[:-1] + squarewith(q, h, a)[:-1])
    else:
        I = tau(y)
        for d in product((-1, 1), repeat=2):
            n = (1,) + d
            x = y
            for j, r in zip(I, n):
                x = move(x, j, r)
            A = [move(x, j, -2 * r) for j, r in zip(I, n)]
            B = [move(A[i], I[(i + 1) % 3], -2 * n[(i + 1) % 3]) for i in range(3)]
            yield dt.circuit(tuple(v for k in range(3) for v in (A[k], B[k])))


def straights(x, k):
    a, h = move(x, k, -2), move(x, k, 2)
    yield (a, x, h)
    for j in J:
        if j != k:
            for r in (-2, 2):
                c, b, d = [move(v, j, r) for v in (a, x, h)]
                yield (a, c, b, x, h)
                yield (a, x, b, d, h)
                yield (a, c, b, d, h)


def morepaths(p):
    i, j = tau(p)
    for n in J:
        for u in product(*[(1,) if k == i else (-1, 1) if k in (j, n) else (0,) for k in J]):
            if n == i and u[i] != 1:
                continue
            R = (i, j, n, n)
            x = p
            for k in R:
                x = move(x, k, u[k])
            A = []
            for pi in sorted(set(permutations(R))):
                g = [x]
                for k in pi:
                    g.append(move(g[-1], k, -2 * u[k]))
                A.append(tuple(g))
            yield A


class Ward(Twist):
    def straight(self, x, k):
        U = list(straights(x, k))
        self.psd(self.gram(U))

    def pay(self, t, level):
        h = dt.labels(t)
        if h[0] not in ("b", "d"):
            raise ValueError(h)
        P = h[1:]
        decomps = [P]
        if h[0] == "d":
            (y,) = set(upper(P[0])) & set(upper(P[1])) & set(upper(P[2]))
            B = tuple(tuple(2 * j - i for i, j in zip(z, y)) for z in P)
            decomps.append(B)
        elif len(h[1:]) != 2:
            raise ArithmeticError()
        seen = set(q for z in decomps for q in z)
        g = self.real(t)
        l, m, w = self.lhw
        for pos in range(6):
            v = t[pos:] + t[:pos]
            a, r = v[:2]
            e = center((a, r))
            X = upper(e)
            R = sum(self.real(dt.circuit(squarewith(p, a, r)[:-1] + v[1:])) for p in X)
            M = R - 6 * g + sum(self.s(p) for p in X)
            if self.limit:
                n, b1 = self.limit
                self.pos(n * (1 - g) - b1 * M)
            else:
                self.pos(6 * m * (1 - g) - w * M)
            A = []
            for p in X:
                if p in seen or level >= 2:
                    if p in seen or level >= 3:
                        k = self.s(p) - self.weighted(p, t)
                    else:
                        matcode = tuple(center((i, j)) for i, j in zip(t, t[1:] + t[:1]))
                        key = min(
                            (
                                q,
                                min(
                                    w[i:] + w[:i]
                                    for u in [tuple(row)]
                                    for w in (u, u[::-1])
                                    for i in range(6)
                                ),
                            )
                            for q, *row in zip(*map(b.orbit, (p,) + matcode))
                        )
                        k = self.variable(("msix", key), 0, 4)
                    self.pos(k, 2 * self.s(p) - k, m * (1 - g) - w * k)
                    A.append(k)
                    if level >= 2:
                        for W in decomps:
                            self.pos(len(W) * sum(self.a(p, z) for z in W) - k)
            if len(A) == len(X):
                self.zero(M - sum(A))
            else:
                other = [p for p in X if p not in seen]
                self.pos(M - sum(A))
                for W in decomps:
                    self.pos(len(W) * sum(self.a(p, z) for p in other for z in W) - M + sum(A))

    def add(self, dep, level=1, short=1):
        Z = list(b.boxes(dep))
        P, N = Z[dep - 1]
        if short:
            V = {u for y in N if len(tau(y)) == 1 for u in lower(y)}
            for x in reps(V):
                for k in J:
                    self.straight(x, k)
            for p in reps(P):
                for U in morepaths(p):
                    self.psd(self.gram(U))
        if level:
            for y in reps(N):
                for t in six(y):
                    self.pay(t, level)
        return self


if __name__ == "__main__":
    from starfind import log, solve, compress
    import sys

    for a in sys.argv[1:]:
        l, h, d, r, cap, cdep, wdep, level = map(int, a.split(","))
        obj = (
            Ward()
            .setup(l, h, d, r, cap=(cap, 100) if cap else None)
            .supplement(cdep, 3)
            .add(wdep, level)
        )
        pr = obj.package()
        log(a, len(pr[1]), len(pr[2]), len(pr[3]), len(pr[4]))
        if l:
            y, H, val = solve(*pr)
            lb, pack = compress(pr, y, H)
            open("ward" + a + ".xz", "wb").write(pack)

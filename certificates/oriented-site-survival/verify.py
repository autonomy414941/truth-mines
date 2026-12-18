"""Replay the oriented-site drift inequalities using arbitrary precision integers."""

import itertools
import json
import sys


N, B, L, R = 7, 3, 4, 3
H = N + B + 2
BITS = (0, 1)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def array(x, *shape):
    if shape:
        require(type(x) is list and len(x) == shape[0], "bad dimensions")
        for y in x:
            array(y, *shape[1:])
    else:
        require(type(x) is int, "expected integer")


def weight(i):
    return 20 * i - 9


def generator(k):
    return [0] + [weight(i) for i in range(1, k + 1)] if k else [20]


def in_cone(x):
    require(len(x) <= 10, "cone support")
    # Coefficients on the non-origin rays are differences of consecutive
    # ratios x[i] / weight(i), using zero beyond the last coordinate.
    require(min(x) >= 0, "negative cone coordinate")
    for i in range(1, len(x) - 1):
        require(x[i] * weight(i + 1) >= x[i + 1] * weight(i), "cone slope")


def mix(probs, xs):
    return [sum(p * t for p, t in zip(probs, row, strict=True))
            for row in zip(*xs, strict=True)]


class Witness:
    def __init__(self, data):
        require((data["width"], data["radius"], data["look"]) == (N, B, [L, R]),
                "geometry")
        self.p, self.q = data["p"]
        array(data["p"], 2)
        require((self.p, self.q) == (577, 800), "wrong probability")
        self.a, self.step = data["column_scale"], data["step"]
        self.scale, self.slope = data["form_scale"], data["slope"]
        require(self.slope == self.scale, "unit height increment")
        for x in (self.a, self.step, self.scale, self.slope):
            array(x)
        require(self.scale > 0 and self.a > 0 and 0 <= 9 * self.step <= 4 * self.a,
                "invalid scales or step")
        self.transfers, self.forms = data["transfer"], data["forms"]
        self.g, self.diag = data["height"], data["diagonals"]
        array(self.transfers, 2, N, N + 1)
        array(self.forms, 8, N, N)
        array(self.g, N + 1)
        array(self.diag, 2 * B + 1)

    def column(self, b, j):
        if j < N:
            return self.transfers[b][j]
        return [0] * (j - 1) + [self.step, self.a - 2 * self.step, self.step]

    def apply(self, b, x):
        out = [0] * max(len(x) + 1, N + 1)
        for j, t in enumerate(x):
            if t:
                for i, v in enumerate(self.column(b, j)):
                    out[i] += t * v
        return out

    def gmin(self, i, j):
        k = min(i, j)
        return self.g[k] if k <= N else self.g[N] + (k - N) * self.slope

    def form(self, tag, i, j):
        if tag is None:
            return self.gmin(i, j)
        if max(i, j) < N:
            return self.forms[tag][i][j]
        return self.gmin(i, j) + (self.diag[B + j - i] if abs(j - i) <= B else 0)

    def diff(self, new, old, b, z, i, j):
        # D_new(T_b e_i, e_j) - D_old(e_i, T_z e_j)
        return (sum(x * self.form(new, k, j) for k, x in enumerate(self.column(b, i)))
                - sum(y * self.form(old, i, k) for k, y in enumerate(self.column(z, j))))

    def boundary(self):
        require(self.g[0] > 0, "boundary scale")
        require(self.column(0, 0) == [self.a] + [0] * N, "origin")
        require(2 * sum(self.column(1, 0)) <= self.a, "singleton")
        for j in range(N):
            require(sum(self.column(0, j)) == self.a, "mass")
            require(self.form(0, 0, j) == self.form(0, j, 0) == self.g[0], "boundary")
        for b in BITS:
            for j in range(N + 1):
                moment = sum(x * self.gmin(i, i) for i, x in enumerate(self.column(b, j)))
                require(moment == self.a * self.g[j], "height")
                in_cone(self.apply(b, generator(j)))
            k = N + 1
            base = self.apply(b, generator(k))
            for i, y in enumerate(generator(k)):
                base[i] -= self.a * y
            base[k] += self.step * weight(k + 1)
            base[k + 1] -= self.step * weight(k)
            in_cone(base)
            for i, j in itertools.product(range(H), repeat=2):
                require(self.diff(None, None, b, b, i, j) == 0, "adjoint identity")

    def law(self, a, b):
        return (self.q - self.p, self.p) if a or b else (self.q, 0)

    def residual(self, a, b, c, t):
        # The local difference, grouped by the bit t of the intermediate
        # row. All terms have the same denominator q^3 * a * scale.
        def entry(i, j):
            return sum(self.law(a, b)[s] * self.law(b, c)[t] * self.law(s, t)[z]
                       * self.diff(4*b + 2*c + t, 4*a + 2*b + s, b, z, i, j)
                       for s, z in itertools.product(BITS, repeat=2))
        return [[entry(i, j) for j in range(H)] for i in range(H)]

    def prefix(self, left, k):
        x = generator(k)
        for b in left:
            x = self.apply(b, x)
        return (x + [0] * H)[:H]

    def suffix(self, right, h, k):
        y = [generator(k) if s == h else [0] * (k + 1) for s in BITS]
        for j in reversed(range(R)):
            law = self.law(right[j], right[j + 1])
            y = [mix([law[t] * self.law(s, t)[z] for t in BITS for z in BITS],
                     [self.apply(z, y[t]) for t in BITS for z in BITS])
                 for s in BITS]
        return (y[0] + [0] * H)[:H] + (y[1] + [0] * H)[:H]

    def drift(self):
        lefts = list(itertools.product(BITS, repeat=L))
        rights = list(itertools.product(BITS, repeat=R + 1))
        xs = {u: [self.prefix(u, i) for i in range(H + L + 1)] for u in lefts}
        ys = {v: [self.suffix(v, h, j) for h in BITS for j in range(H + R + 1)]
              for v in rights}
        count = strict = 0
        for a, b, c in itertools.product(BITS, repeat=3):
            r0, r1 = [self.residual(a, b, c, t) for t in BITS]
            matrix = [x + y for x, y in zip(r0, r1, strict=True)]
            for u in lefts:
                if u[-1] != a:
                    continue
                rows = [mix(x, matrix) for x in xs[u]]
                for v in rights:
                    if v[0] != c:
                        continue
                    for i, row in enumerate(rows):
                        for k, col in enumerate(ys[v]):
                            d = sum(x*y for x, y in zip(row, col, strict=True))
                            if d < 0:
                                raise ValueError(f"negative drift at {u} {b} {v} {i} {k}")
                            count += 1
                            strict += int(d > 0)
        print(f"Verified {count} local drift inequalities ({strict} strict).")


def main():
    with open(sys.argv[1], encoding="utf-8") as src:
        w = Witness(json.load(src))
    if sys.argv[2:] == ["--lower-p"]:
        w.p = 552
    elif sys.argv[2:] == ["--break-height"]:
        w.g[2] += 1
    else:
        require(len(sys.argv) == 2, "unexpected arguments")
    w.boundary()
    w.drift()


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        sys.exit(str(exc))

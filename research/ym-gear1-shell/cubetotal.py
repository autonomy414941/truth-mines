"""Give any three-cube the full stabilizer, and bound its six-face sum."""

import boxstar as b
from boxstar import tiles, tau, lower, upper, reps, origin, mat, lin, shape, move
from axialslice import Sheet
from itertools import permutations, product
from functools import lru_cache

Y = (0, 0, 1, 0)


def shells(n):
    P = set(lower(Y))
    for k in range(n + 1):
        N = {y for p in P for y in b.joins(p)}
        yield P, N
        P = P | {q for y in N for q in tiles(y)}


@lru_cache(None)
def image(x):
    return tuple(
        tuple(Y[a] + h * (x[i] - Y[i]) for a, (i, h) in enumerate(zip(p, s)))
        for p, s in b.rotations
    )


def configure():
    if (
        b.shape.cache_info().currsize
        or b.orbit.cache_info().currsize
        or b.flip.cache_info().currsize
        or b.cyclic.cache_info().currsize
    ):
        raise RuntimeError("Fresh process needed")
    b.rotations = [
        (t + (3,), s)
        for t in permutations((0, 1, 2))
        for s in product((-1, 1), repeat=4)
    ]
    b.orbit = image
    b.boxes = shells


class Cube(Sheet):
    scalar = b.Program.scalar

    def total(self, d, r, smax, dmax, cd, wd, pd, pm):
        self.cap = smax
        self.setup(0, smax, d, r, cap=(dmax, 100))
        if cd:
            self.supplement(cd, 3)
        if wd:
            self.add(wd, 1)
        if pd:
            self.more(pd, pm, 1, 1)
        self.pos(1076685 - 100000 * self.obj)
        self.obj = -sum(self.s(p) for p in lower(Y))
        return self


if __name__ == "__main__":
    from starfind import log, solve, compress
    import sys

    configure()
    for name in sys.argv[1:]:
        Q = Cube().total(*map(int, name.split(",")))
        pr = Q.package()
        log(name, len(pr[1]), len(pr[2]), len(pr[3]), len(pr[4]))
        y, H, ans = solve(*pr)
        lb, pack = compress(pr, y, H)
        open("total" + name + ".xz", "wb").write(pack)

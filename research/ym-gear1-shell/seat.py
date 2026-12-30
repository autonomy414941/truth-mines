"""Five shells about a vertex or four-cube. Two exact dual witnesses."""

from pathlib import Path
import sys, subprocess
from fractions import Fraction as Q
from hopfprice import ceiling
from starproof import require
import boxstar as b
from boxstar import tiles
from axialslice import Sheet
from itertools import permutations, product
from functools import lru_cache

Y = None


def shells(n):
    P = set(tiles(Y))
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


def configure(is_cube):
    global Y
    Y = (0, 0, 1, 1) if is_cube else (1, 1, 0, 0)
    require(len(b.tau(Y)) == 4 * is_cube and len(set(tiles(Y))) == 24, "anchor")
    if (
        b.shape.cache_info().currsize
        or b.orbit.cache_info().currsize
        or b.flip.cache_info().currsize
        or b.cyclic.cache_info().currsize
    ):
        raise RuntimeError("Fresh process needed")
    b.rotations = [
        (t, s) for t in permutations((0, 1, 2, 3)) for s in product((-1, 1), repeat=4)
    ]
    b.orbit = image
    b.boxes = shells


class Seat(Sheet):
    scalar = b.Program.scalar

    def total(self, d, r, smax, dmax, cd, wd, pd, pm, top):
        self.cap = smax
        self.setup(0, smax, d, r, cap=(dmax, 100))
        if cd:
            self.supplement(cd, 3)
        if wd:
            self.add(wd, 1)
        if pd:
            self.more(pd, pm, 1, 1)
        if top:
            self.masks(1, top, 1)
        self.pos(1076685 - 100000 * self.obj)
        self.obj = -sum(self.s(p) for p in tiles(Y))
        return self


def bound(cube):
    configure(cube)
    tag, cost, m, n = (
        ("peakC", "4.25904", ".596", ".569") if cube else ("peakV", "4.146742", ".588", ".562")
    )
    H = Q(cost) / 2
    require(H < 6 * Q(m) ** 2 < 12 and H - H * H / 24 < 6 * Q(n) ** 2, "two caps")
    ceiling(Seat().total(5, 3, 50, 150, 2, 3, 1, 2, 524), tag, Q(cost))


if __name__ == "__main__":
    x = Path(__file__).resolve()
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if sys.argv[1:] == ["vertex"]:
        bound(False)
    elif sys.argv[1:] == ["cube"]:
        bound(True)
    elif sys.argv[1:] in [[], ["tail"]]:
        if len(sys.argv) == 1:
            subprocess.run(args + [str(x.with_name("hopfprice.py"))], check=True)
        for kind in ["vertex", "cube"]:
            subprocess.run(args + [str(x), kind], check=True)
        subprocess.run(args + [str(x.with_name("peakform.py"))], check=True)
        print("PASS both uniform action and sine caps with form and square-root bounds")
    else:
        raise ValueError(sys.argv)

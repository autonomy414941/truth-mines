"""Sum the 16 Green entries. All calculations are integers or fractions."""

from palm import Palm, b, upper, lower, origin, cache
from fourpoints import G, table
from fractions import Fraction as Q
from starproof import require, check
from starchain import FULL
from pathlib import Path
import sys, subprocess, json, lzma


@cache
def points(p, cube):
    go = upper if cube else lower
    K = sorted({i for j in go(p) for i in go(j)})
    require(len(K) == 4, "corner count")
    return K


def key(x, y):
    require(all((u - v) % 2 == 0 for u, v in zip(x, y)), "lattice")
    return tuple(sorted(abs(u - v) // 2 for u, v in zip(x, y)))


def weight(p, cube):
    return sum(G[key(x, y)] for x in points(origin, cube) for y in points(p, cube))


def rates(cube):
    table()
    B = list(b.boxes(5))
    P = B[4][0]
    A = B[5][0] - P
    for i in points(origin, cube):
        require(set(b.tiles(i)) <= B[2][0], "source support")
    for p in b.reps(P):
        require(set(b.neighborhood(p, b.J)) <= B[4][1], "link or cell")
        require(
            all(
                tuple(2 * v - u for u, v in zip(p, y)) in B[5][0]
                for y in b.neighborhood(p, b.J)
            ),
            "translation",
        )
    tail = max(weight(p, cube) for p in b.reps(A))
    R = {p: weight(p, cube) for p in b.reps(P)}
    require(len(R) == 73 and tail == 58974, ("shell", tail))
    require(sum(len(set(b.orbit(p))) for p in R) == len(P), "orbit count")
    return tail, R


def objective(model, cube):
    t, R = rates(cube)
    t = (t + 249) // 250
    require(t == 236, "tail charge")
    model.obj = sum(
        (t - (q + 249) // 250) * len(set(b.orbit(p))) * model.s(p) for p, q in R.items()
    )
    return model


def replay(model, cube, name, cap):
    objective(model, cube)
    raw = Path(__file__).with_name(name + ".xz").read_bytes()
    bound = check(model.package(), json.loads(lzma.decompress(raw)))
    ceiling = (236 * FULL - bound) / 32000
    require(ceiling < Q(cap), ("cap", ceiling))
    print(name, bound, "upper", ceiling, flush=True)


def audit():
    for j, name, cap in [(0, "markedGv", ".477719"), (1, "markedGc", ".490695")]:
        replay(Palm().make(4, 3, 2, 3, 1, 1, j), j, name, cap)
    print("PASS Green energy of the stationary action")


if __name__ == "__main__":
    here = Path(__file__).resolve()
    if sys.argv[1:] not in ([], ["tail"]):
        raise ValueError(sys.argv)
    if len(sys.argv) == 1:
        subprocess.run(
            [
                sys.executable,
                "-E",
                "-B",
                "-O",
                "-W",
                "error",
                str(here.with_name("marks.py")),
            ],
            check=True,
        )
    audit()

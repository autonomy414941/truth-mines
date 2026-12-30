"""Schur comparison after averaging a complete plaquette. From LXXX."""

import boxstar as b
import seat
from fourpoints import G, corners
from hopfprice import ceiling
from starproof import check, require
from starchain import FULL
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys, subprocess, json, lzma
from weave import Weave


def vertex():
    seat.configure(False)
    P = list(b.boxes(5))[-1][0]
    for e in product(range(-5, 6), repeat=4):
        if sum(map(abs, e)) > 5:
            continue
        y = tuple(x + 2 * j for x, j in zip(seat.Y, e))
        require(set(b.tiles(y)) <= P, "cover")
    c = {}
    for p in P:
        W = {q for t in b.lower(p) for q in b.lower(t)}
        require(len(W) == 4, "corners")
        A = sum(G[tuple(sorted(abs(x - y) // 2 for x, y in zip(q, seat.Y)))] for q in W)
        c[p] = (A + 99) // 100
    obj = seat.Seat().total(5, 3, 50, 150, 2, 3, 1, 2, 524)
    obj.obj = sum((82 - c[p]) * obj.s(p) for p in sorted(P))
    raw = Path(__file__).with_name("vertexG.xz").read_bytes()
    lb = check(obj.package(), json.loads(lzma.decompress(raw)))
    print("vertex row", lb, "upper", (82 * FULL - lb) / 20000, flush=True)
    require((82 * FULL - lb) / 20000 < Q(".669114"), "vertex row sum")


def faces(cube):
    o = Weave().local(4, 3, 50, 150, 2, 3, 1, 2, 524, int(cube), 1)
    ceiling(o, "quadC" if cube else "quadV", 2 * Q("5.739326" if cube else "5.183342"))
    corners(cube)


if __name__ == "__main__":
    here = Path(__file__).resolve()
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if sys.argv[1:] == ["vertex"]:
        vertex()
    elif sys.argv[1:] == ["primal"]:
        faces(False)
    elif sys.argv[1:] == ["dual"]:
        faces(True)
    elif sys.argv[1:] in [[], ["tail"]]:
        if len(sys.argv) == 1:
            subprocess.run(args + [str(here.with_name("seat.py"))], check=True)
        for j in ["vertex", "primal", "dual"]:
            subprocess.run(args + [str(here), j], check=True)
        print("PASS form cap 5/8 on vertices and .649 on four-cubes")
    else:
        raise ValueError(sys.argv)

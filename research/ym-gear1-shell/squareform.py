"""Lattice Schur bounds with a four-site constraint on GH."""

import sys, subprocess, json, lzma
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations, product
from starproof import check, require
from starchain import FULL
from fourpoints import G, table
from palgreen import replay, key, points
from weave import Weave
import seat
import boxstar as b


def constants(j):
    return (
        [Q("1.86456"), Q(".464741"), Q(".485773"), Q(".066"), Q(4, 7), 33],
        [Q("2.10152"), Q(".479902"), Q(".493717"), Q(".063"), Q(".595"), 188],
    )[j]


def square():
    for j in range(2):
        cap = constants(j)[2]
        z = Weave().local(4, 3, 40, 150, 2, 3, 1, 2, 475, j, 1)
        replay(z, j, "squareGc" if j else "squareGv", cap)


def peak(j):
    name = "maxDual" if j else "maxVertex"
    seat.configure(bool(j))
    P = list(b.boxes(5))[-1][0]
    for e in product(range(-5, 6), repeat=4):
        if sum(map(abs, e)) <= 5:
            require(
                set(b.tiles(tuple(x + 2 * k for x, k in zip(seat.Y, e)))) <= P, "cover"
            )
    coeff = {}
    for p in P:
        A = sum(G[key(seat.Y, v)] - 84000 * int(seat.Y == v) for v in points(p, j))
        coeff[p] = (A + 99) // 100
    obj = seat.Seat().total(5, 3, 35, 134, 2, 3, 1, 2, 436)
    for run in range(2):
        if run:
            obj.obj = sum((82 - coeff[p]) * obj.s(p) for p in sorted(P))
        tag = name + ("J" if run else "H")
        data = Path(__file__).with_name(tag + ".xz").read_bytes()
        lb = check(obj.package(), json.loads(lzma.decompress(data)))
        cap = (82 * FULL - lb) / 20000 if run else -lb / 2
        print(tag, lb, cap, flush=True)
        require(cap < constants(j)[run], ("peak", cap))


def touch(A):
    for i, j in combinations(range(4), 2):
        for a in A:
            for s, t in product([-1, 1], repeat=2):
                yield frozenset(
                    tuple(
                        x + int(k == i) * u * s + int(k == j) * v * t
                        for k, x in enumerate(a)
                    )
                    for u, v in product(range(2), repeat=2)
                )


def contrast():
    table()
    A = [p + (0, 0) for p in product(range(2), repeat=2)]
    D = set(A) | {
        x[:i] + (x[i] + s,) + x[i + 1 :] for x in A for i in range(4) for s in (-1, 1)
    }
    hi = [0, 0]
    for C in set(touch(D)):
        v = [
            sum(G[tuple(sorted(abs(a - b) for a, b in zip(x, y)))] for y in C)
            for x in A
        ]
        p = int(A[-1] in C)
        hi[p] = max(hi[p], sum(v) - 6 * (v[0] - 140))
    require(hi == [39774, 230454], "contrast")
    print("Four corner contrast", hi)


def schur(j):
    P, B, R, a, l, M = constants(j)
    C = Q(".04") * FULL / 2 + Q(".191") * P
    floor = (4 * R - C) / 6
    E = Q(".084")
    K = B + E * P
    D = Q(".164418")
    F = Q(".339711")
    require(
        Q(".063103") * FULL / 2 < F and D == Q(".227521") - Q(".063103"),
        "elementary bound",
    )
    switch = F + D * (B - F) / (D - E)
    require(
        0 < floor < F < l < switch < K
        and 0 < a < E < D
        and l > a * P
        and a < Q(".124"),
        "domain",
    )
    require(R < l and floor < R, "raise")

    def d(y):
        low = max(Q(0), (y - F) / D, (y - B) / E)
        require(0 <= low <= P, "lower")
        return (y - l) / (l - a * (P if y >= l else low))

    configs = [
        [154935 - 1000000 * a, 29935, 29935, 12716],
        [29935, 8247, 12716, 5459],
        [29935, 12716, 12716, 7736],
    ]
    costs = []
    for v in product([floor, F, switch, l, K], repeat=3):
        x = 4 * R - sum(v)
        if floor <= x <= K:
            scores = sorted(map(d, v + (x,)), reverse=True)
            for w in configs:
                costs.append(
                    sum(
                        (y if z >= 0 else y - 35) * z
                        for y, z in zip(sorted(w, reverse=True), scores)
                    )
                )
    r = Q(".227")
    t = Q(5, 3)
    z = (K - a * P) / (l - a * P)
    require(
        t * l < 1 and t * P < 8 and 1 + t * l * r * z / ((r - a) * (1 - t * l)) < M,
        "product",
    )
    require(max(costs) < -40, "rows")
    print(j, len(costs), max(costs), "form", l, "product", M, flush=True)


if __name__ == "__main__":
    here = Path(__file__).resolve()
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if sys.argv[1:] in ([], ["tail"]):
        contrast()
        for j in range(2):
            schur(j)
        if len(sys.argv) == 1:
            subprocess.run(args + [str(here.with_name("nextsix.py"))], check=True)
        for task in ("square", "peak0", "peak1"):
            subprocess.run(args + [str(here), task], check=True)
        print("PASS Schur 4/7 and .595")
    elif sys.argv[1:] == ["square"]:
        square()
    elif sys.argv[1:] in (["peak0"], ["peak1"]):
        peak(int(sys.argv[1][-1]))
    elif sys.argv[1:] == ["algebra"]:
        contrast()
        for j in range(2):
            schur(j)
    else:
        raise ValueError(sys.argv)

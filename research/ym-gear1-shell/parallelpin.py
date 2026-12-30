"""Kato load for simultaneously changing every link parallel to one axis.
The direct Green row bound uses an arbitrary center, not a peak conditioning.
"""

import json, lzma, subprocess, sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import boxstar as b
from axialslice import Sheet, E, configure, tau, cost, G, rank
from green3exact import run
from starchain import FULL
from starproof import check, require


def last():
    configure()
    run()
    pt, _ = list(b.boxes(4))[4]
    for x in product(range(-4, 5), repeat=3):
        if sum(map(abs, x)) <= 4:
            e = (E[0],) + tuple(y + 2 * z for y, z in zip(E[1:], x))
            require(set(b.upper(e)) <= pt, ("missing plaquette", x))
    counts = {}
    for p in pt:
        if 0 in tau(p) and p[0] == E[0]:
            for e in b.lower(p):
                if tau(e) == (0,):
                    require(sum(map(int, str(rank(e)))) <= 6, "table range")
            v = cost(p, 0)
            counts[v] = counts.get(v, 0) + 1
    require(262 + 227 == 489 and 2 * 227 < 489, "tail")
    print(len(pt), sum(counts.values()), "faces, layer faces", flush=True)
    P = Sheet().assemble_sheet(4, 3, 50, 160, 2, 3, 1, 2, 0, 489)
    data = json.loads(lzma.decompress(Path(__file__).with_name("slice049.xz").read_bytes()))
    bound = check(P.package(), data)
    price = (489 * FULL - bound) / 10000
    print("objective", bound, "Kato load at most", price, flush=True)
    require(price < Q(99222, 100000), "load")
    print("PASS for every parallel layer after LXXVII")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        subprocess.run(
            [sys.executable, "-E", "-B", "-O", "-W", "error", str(Path(__file__).with_name("layer.py"))],
            check=True,
        )
    elif sys.argv[1:] != ["tail"]:
        raise ValueError(sys.argv)
    last()

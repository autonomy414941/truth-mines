"""Uniform triangular flux price and a quantitative relative hinge test.
Three symmetry groups use fresh interpreters. No floating solver is needed.
"""

import subprocess, sys, json, lzma
from pathlib import Path
from math import comb
from fractions import Fraction as Q
from starproof import check, require
from starchain import proof


def numbers():
    pi, P = Q("3.14159"), Q("3.14160")
    # Jensen length, periodic Wirtinger, horizontal price and chord price.
    x = Q(95, 100)
    require(
        1 - x * x / 2 + x**4 / 24 - x**6 / 720 + x**8 / 40320 < 1 - Q("2.505") / 6,
        "perimeter",
    )
    require((6 * x) ** 2 / (2 * pi) < Q("5.18"), "area")
    r = Q("1.021")
    for x in [Q(".70"), Q("5.18")]:
        require(r * r * x * (2 * pi - x) > 4, "horizontal")
    require(r * (1 - Q(".7") ** 2 / 24) > 1, "chord")
    k = 2 * r * (4 * P**2 / 27)
    require(6 * k * k * (1 + (1 + Q(".867")) ** 2) < Q("15.5") ** 2, "Cauchy")
    # Elementary four-dimensional lattice Green upper bound.
    z = Q(0)
    for n in range(50):
        w = comb(2 * n, n) * sum(
            comb(n, i) ** 2 * comb(2 * i, i) * comb(2 * (n - i), n - i)
            for i in range(n + 1)
        )
        z += Q(w, 8 ** (2 * n + 1))
    z += P**2 / (32 * 99)
    require(z < Q(".16"), "G4")
    require(Q(".22") * (Q(".22") - Q(".098")) > Q(".16") / 6, "point")
    require(6 * Q(9, 8) * 12 * P**2 / 11 < Q("8.54") ** 2, "mass")
    require(Q(".098") * Q("8.54") + Q(3, 4) < Q("1.59"), "square")
    a = Q(".0385")
    require(
        Q("15.5") ** 2 * Q("1.59") * a * a + 4 * Q("4.87") * Q("1.21") * Q(".22") * a
        < Q(38, 49),
        "relative",
    )
    require(4 * Q(1, 30) ** 2 / 3 < a * a, "maximum")
    print(
        "six-step flux, G4, improved divergence and relative hinge constants PASS",
        flush=True,
    )


def ceiling(obj, name, top):
    value = check(
        obj.package(),
        json.loads(
            lzma.decompress(Path(__file__).with_name(name + ".xz").read_bytes())
        ),
    )
    print(name, -value, flush=True)
    require(-value < top, "upper ceiling")


def run():
    here = Path(__file__).resolve()
    if sys.argv[1:] == ["money"]:
        numbers()
    elif sys.argv[1:] == ["cube"]:
        from cubetotal import Cube, configure

        configure()
        ceiling(Cube().total(4, 3, 50, 160, 2, 3, 1, 2), "fan251", Q("2.505"))
    elif sys.argv[1:] == ["link"]:
        from pivotlink import PivotLink, configure

        configure()
        proof(
            PivotLink().assemble(150, 160, 4, 3, 50, 2, 3, 1, 553, 1, 2, 1, 2), "fan150"
        )
    elif sys.argv[1:] == ["face"]:
        from shellcap import Ceiling

        ceiling(Ceiling().buildcap(4, 3, 50, 160, 0, 2, 3, 1), "fan524", Q("5.24"))
    elif sys.argv[1:] in ([], ["tail"]):
        args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
        if len(sys.argv) == 1:
            subprocess.run(args + [str(here.with_name("parallelpin.py"))], check=True)
        numbers()
        for step in ["cube", "link", "face"]:
            subprocess.run(args + [str(here), step], check=True)
        print("PASS after LXXVII. The transverse load bound in LXXVIII is independent.")
    else:
        raise ValueError(sys.argv)


if __name__ == "__main__":
    run()

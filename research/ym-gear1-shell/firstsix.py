"""Six-shell descendant from the oriented maximal-square system of TripleStar."""

import sys, subprocess
from pathlib import Path
from fractions import Fraction as Q
from hopfprice import ceiling
from starchain import proof


def run(which):
    if which == "link":
        from pivotlink import PivotLink, configure

        configure()
        proof(
            PivotLink().assemble(134, 150, 4, 3, 40, 2, 3, 1, 524, 1, 2, 1, 2),
            "star134",
        )
    elif which == "face":
        from shellcap import Ceiling

        ceiling(Ceiling().buildcap(4, 3, 40, 150, 0, 2, 3, 1), "star475", Q("4.75"))
    elif which == "triple":
        from triples import Three

        proof(
            Three().master(35, 40, 6, 3, 134, 2, 3, 1, 2, 475, 1, 2, 2, 1, 2, 3),
            "chord35",
        )
    else:
        raise ValueError(which)


if __name__ == "__main__":
    here = Path(__file__).resolve()
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if sys.argv[1:] in [[], ["tail"]]:
        if len(sys.argv) == 1:
            subprocess.run(args + [str(here.with_name("trinet.py"))], check=True)
        for j in ["link", "face", "triple"]:
            subprocess.run(args + [str(here), j], check=True)
        print("PASS link < 1.34, sum of four link totals < 4.75, max s < .35")
    else:
        run(*sys.argv[1:])

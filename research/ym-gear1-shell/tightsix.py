"""Third descent, with two independent four-shell comparisons."""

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
            PivotLink().assemble(117, 124, 4, 3, 32, 2, 3, 1, 436, 1, 2, 1, 2),
            "star117",
        )
    elif which == "face":
        from shellcap import Ceiling

        ceiling(Ceiling().buildcap(4, 3, 32, 124, 0, 2, 3, 1), "star411", Q("4.11"))
    elif which == "triple":
        from triples import Three

        proof(
            Three().master(30, 32, 6, 3, 118, 2, 3, 1, 2, 411, 1, 2, 2, 1, 2, 3),
            "chord30",
        )
    else:
        raise ValueError(which)


if __name__ == "__main__":
    here = Path(__file__).resolve()
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if sys.argv[1:] in [[], ["tail"]]:
        if len(sys.argv) == 1:
            subprocess.run(args + [str(here.with_name("nextsix.py"))], check=True)
        for j in ["face", "link", "triple"]:
            subprocess.run(args + [str(here), j], check=True)
        print("PASS link < 1.17, sum of four link totals < 4.11, max s < .30")
    else:
        run(*sys.argv[1:])

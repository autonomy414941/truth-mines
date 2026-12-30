"""The second six-shell descent. The face bound precedes the link bound."""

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
            PivotLink().assemble(124, 134, 4, 3, 35, 2, 3, 1, 436, 1, 2, 1, 2),
            "star124",
        )
    elif which == "face":
        from shellcap import Ceiling

        ceiling(Ceiling().buildcap(4, 3, 35, 134, 0, 2, 3, 1), "star436", Q("4.36"))
    elif which == "triple":
        from triples import Three

        proof(
            Three().master(32, 35, 6, 3, 124, 2, 3, 1, 2, 436, 1, 2, 2, 1, 2, 3),
            "chord32",
        )
    else:
        raise ValueError(which)


if __name__ == "__main__":
    here = Path(__file__).resolve()
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if sys.argv[1:] in [[], ["tail"]]:
        if len(sys.argv) == 1:
            subprocess.run(args + [str(here.with_name("firstsix.py"))], check=True)
        for j in ["face", "link", "triple"]:
            subprocess.run(args + [str(here), j], check=True)
        print("PASS link < 1.24, sum of four link totals < 4.36, max s < .32")
    else:
        run(*sys.argv[1:])

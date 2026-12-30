"""From four to five link shells and a sharper maximal-face cap."""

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
            PivotLink().assemble(112, 117, 4, 3, 30, 2, 3, 1, 411, 1, 2, 1, 2),
            "star112",
        )
    elif which == "five":
        from pivotlink import PivotLink, configure

        configure()
        proof(
            PivotLink().assemble(102, 112, 5, 3, 30, 2, 3, 1, 394, 1, 2, 1, 2),
            "star102",
        )
    elif which == "face":
        from shellcap import Ceiling

        ceiling(Ceiling().buildcap(4, 3, 30, 117, 0, 2, 3, 1), "star394", Q("3.94"))
    elif which == "triple":
        from triples import Three

        proof(
            Three().master(28, 30, 6, 3, 112, 2, 3, 1, 2, 394, 1, 2, 2, 1, 2, 3),
            "chord28",
        )
    else:
        raise ValueError(which)


if __name__ == "__main__":
    here = Path(__file__).resolve()
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if sys.argv[1:] in [[], ["tail"]]:
        if len(sys.argv) == 1:
            subprocess.run(args + [str(here.with_name("tightsix.py"))], check=True)
        for j in ["face", "link", "five", "triple"]:
            subprocess.run(args + [str(here), j], check=True)
        print("PASS link < 1.02, sum of four link totals < 3.94, max s < .28")
    else:
        run(*sys.argv[1:])

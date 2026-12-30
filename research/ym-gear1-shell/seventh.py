"""One seven-shell estimate, then two feedback bounds using the same action cap."""

from pathlib import Path
from fractions import Fraction as Q
import subprocess, sys
from hopfprice import ceiling
from starchain import proof


def one(mark):
    if mark == "peak":
        from triples import Three

        proof(
            Three().master(25, 28, 7, 3, 96, 2, 3, 1, 2, 360, 1, 2, 2, 1, 2, 3),
            "chord25",
        )
    elif mark == "sum":
        from shellcap import Ceiling

        ceiling(Ceiling().buildcap(5, 3, 25, 96, 0, 2, 3, 1), "star332", Q("3.32"))
    elif mark == "link":
        from pivotlink import PivotLink, configure

        configure()
        proof(
            PivotLink().assemble(90, 96, 6, 3, 25, 2, 3, 1, 332, 1, 2, 1, 2), "star090"
        )
    else:
        raise ValueError(mark)


if __name__ == "__main__":
    p = Path(__file__).resolve()
    args = [sys.executable, "-B", "-E", "-O", "-W", "error"]
    if sys.argv[1:] in [[], ["tail"]]:
        if len(sys.argv) == 1:
            subprocess.run(args + [str(p.with_name("azimuth.py"))], check=True)
        for mark in ["peak", "sum", "link"]:
            subprocess.run(args + [str(p), mark], check=True)
        print("PASS s < 1/4, four link total < 3.32, single link total < .90")
    else:
        one(*sys.argv[1:])

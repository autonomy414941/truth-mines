"""Four exact local comparisons and the two global Green bounds."""

import sys, subprocess
from pathlib import Path
from fractions import Fraction as Q
from hopfprice import ceiling
from starchain import proof


def local(mark):
    if mark == "sum":
        from shellcap import Ceiling

        ceiling(Ceiling().buildcap(5, 3, 30, 102, 0, 2, 3, 1), "star360", Q("3.60"))
    elif mark == "link":
        from pivotlink import PivotLink, configure

        configure()
        proof(
            PivotLink().assemble(96, 102, 5, 3, 28, 2, 3, 1, 360, 1, 2, 1, 2), "star096"
        )
    elif mark in ("vertex", "cube"):
        from seat import Seat, configure

        dual = mark == "cube"
        configure(dual)
        ceiling(
            Seat().total(6, 3, 28, 102, 2, 3, 1, 2, 360),
            "rms6C" if dual else "rms6V",
            Q("4.008896" if dual else "2.951892"),
        )
    else:
        raise ValueError(mark)


if __name__ == "__main__":
    path = Path(__file__).resolve()
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if sys.argv[1:] in [[], ["tail"], ["scalar"]]:
        if len(sys.argv) == 1:
            subprocess.run(args + [str(path.with_name("rowsix.py"))], check=True)
        if sys.argv[1:] != ["scalar"]:
            for j in ["sum", "link", "vertex", "cube"]:
                subprocess.run(args + [str(path), j], check=True)
        for j in ["azcost.py", "azcontrol.py"]:
            subprocess.run(args + [str(path.with_name(j))], check=True)
        print("PASS both scalar Green bounds")
    else:
        local(*sys.argv[1:])

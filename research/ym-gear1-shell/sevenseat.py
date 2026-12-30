"""Three shell estimates about a face, a site and a four-cube. Run in this directory."""

from pathlib import Path
import sys, subprocess
from fractions import Fraction as Q
from hopfprice import ceiling


def local(k):
    if k == "face":
        from shellcap import Ceiling

        ceiling(Ceiling().buildcap(6, 3, 25, 90, 0, 2, 3, 1), "star318", Q("3.18"))
    elif k in ("vertex", "cube"):
        from seat import Seat, configure

        dual = k == "cube"
        configure(dual)
        # Keep one copy of each transformed cell, even at nontrivial stabilizers.
        from functools import lru_cache
        from seat import image, b

        cells = {}

        @lru_cache(None)
        def images(t):
            return tuple(cells.setdefault(x, x) for x in image.__wrapped__(t))

        b.orbit = images
        ceiling(
            Seat().total(7, 3, 25, 90, 2, 3, 1, 2, 332),
            "rms7C" if dual else "rms7V",
            Q("3.920686" if dual else "2.655330"),
        )
    else:
        raise ValueError(k)


if __name__ == "__main__":
    path = Path(__file__).resolve()
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if sys.argv[1:] in [[], ["tail"], ["scalar"]]:
        if len(sys.argv) == 1:
            subprocess.run(args + [str(path.with_name("seventh.py"))], check=True)
        if sys.argv[1:] != ["scalar"]:
            for k in ("face", "vertex", "cube"):
                subprocess.run(args + [str(path), k], check=True)
        subprocess.run(args + [str(path.with_name("sevenform.py"))], check=True)
        print(
            "PASS arm sums, radial constants and Green forms"
            if sys.argv[1:] != ["scalar"]
            else "PASS scalar checks"
        )
    else:
        local(*sys.argv[1:])

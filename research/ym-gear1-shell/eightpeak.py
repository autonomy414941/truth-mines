"""Eight shells for a square and seven for a link. Run without arguments for the dependency chain."""

from pathlib import Path
import sys, subprocess
from starchain import proof


def peak():
    from triples import Three
    import boxstar as b
    from functools import lru_cache

    cells = {}
    image = b.orbit.__wrapped__

    @lru_cache(None)
    def images(t):
        return tuple(cells.setdefault(x, x) for x in image(t))

    b.orbit = images
    proof(
        Three().master(23, 25, 8, 3, 90, 2, 3, 1, 2, 318, 1, 2, 2, 1, 2, 3),
        "eight23",
    )


if __name__ == "__main__":
    path = Path(__file__).resolve()
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if sys.argv[1:] in [[], ["tail"]]:
        if len(sys.argv) == 1:
            subprocess.run(args + [str(path.with_name("sevenseat.py"))], check=True)
        for k in ("peak", "link"):
            subprocess.run(args + [str(path), k], check=True)
        print("PASS plaquette and link bounds")
    elif sys.argv[1:] == ["peak"]:
        peak()
    elif sys.argv[1:] == ["link"]:
        from pivotlink import PivotLink, configure

        configure()
        proof(
            PivotLink().assemble(85, 90, 7, 3, 23, 2, 3, 1, 318, 1, 2, 1, 2), "link085"
        )
    else:
        raise ValueError(sys.argv[1:])

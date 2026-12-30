"""Two-center proof with no a priori cap on any link or plaquette.
Run as a script. Each change of symmetry uses fresh Python caches.
"""

from fractions import Fraction
from starproof import require, check
from boxstar import Program
from pathlib import Path
import sys, subprocess, json, lzma

FULL = Fraction(1076685, 100000)


def proof(z, name):
    f = Path(__file__).with_name(name + ".xz")
    value = check(z.package(), json.loads(lzma.decompress(f.read_bytes())))
    print(name, value, (10**10 * value.numerator) // value.denominator, flush=True)
    require(value > FULL, "bound")


def nocap():
    frontier = 130
    for l, h, r in [(130, 145, 3), (145, 150, 2), (150, 155, 2), (155, 162, 2), (158, 200, 2)]:
        require(l <= frontier < h, "plaquette coverage")
        proof(Program().setup(l, h, 4, r, cap=None), "free" + str(l))
        frontier = h
    require(frontier == 200, "full coverage")


def links():
    from linkstar import configure, Link

    configure()
    frontier = 400
    for l, h, n in [(400, 500, 3), (450, 840, 2)]:
        require(l <= frontier < h, "link coverage")
        proof(Link().build(l, h, n, 2, 140), "link" + str(l))
        frontier = h
    require(frontier >= 6 * 130 and 140 >= 130, "cap")


def last():
    from linkstar import configure, Link

    configure()
    proof(Link().build(380, 400, 3, 2, 120), "link380")


def shrink():
    from linkstar import configure, Link

    configure()
    for l, h in ((350, 380), (320, 350)):
        proof(Link().build(l, h, 3, 2, 115), "link" + str(l))


def below():
    proof(Program().setup(115, 120, 4, 3), "free115")


def main():
    if len(sys.argv) > 1:
        {
            "shrink": shrink,
            "uncapped": nocap,
            "links": links,
            "better-link": last,
            "better-face": below,
        }[sys.argv[1]]()
        return
    require(12 * Fraction(355, 113) ** 2 / 11 < FULL, "threshold")
    root = Path(__file__).resolve()
    for step in ("uncapped", "links", "LXX", "better-link", "better-face", "shrink"):
        args = [root.with_name("starcheck.py")] if step == "LXX" else [root, step]
        subprocess.run(
            [sys.executable, "-E", "-B", "-O", "-W", "error", *map(str, args)], check=True
        )
    print("PASS. S <= 12 pi^2 / 11 forces s_max < 115/100 and D_max < 320/100.")


if __name__ == "__main__":
    main()

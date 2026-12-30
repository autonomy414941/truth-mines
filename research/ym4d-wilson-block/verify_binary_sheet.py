"""Integer, finite-cell and exact rational checks for the two-strength sheet.

Run beside verify.py and verify_sheet.py. The extremal integral inequalities
are analytic. No floating point or random samples are used.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("verify_sheet.py")))
check, add, plus, edges, reflected, wrap, tile = (
    base[n] for n in ("check", "add", "plus", "edges", "reflected", "wrap", "tile"))


def periodic(data):
    lengths = 64, 64, 32, 32
    selected, caps, core_links = set(), set(), set()
    for z, t in product(range(2), repeat=2):
        for face, color in data.items():
            if z:
                face = reflected(face, 2)
            if t:
                face = reflected(face, 3)
            x, i, j = face
            f = wrap((plus(x, (8, 8, 8+16*z, 8+16*t)), i, j), lengths)
            check(f not in selected)
            selected.add(f)
            for (y, a), sign in edges(f):
                core_links.add((wrap((y, a, a), lengths)[0], a))
                check(8 <= y[0] <= 11 and 7 <= y[1] <= 10)
            if color == "h":
                caps.add(f)
    all_touching = set()
    for x, i in core_links:
        for j in range(4):
            if i == j:
                continue
            for y in (x, add(x, j, -1)):
                all_touching.add(wrap((y, min(i, j), max(i, j)), lengths))
    weak = (all_touching-selected) | caps
    full = selected-caps
    check(caps == {((8, 8, z, t), 0, 1) for z, t in product((8, 24), repeat=2)})
    check(len(full) == 4*203 and len(weak) == 4*1289)
    check(full.isdisjoint(weak) and full | weak == all_touching)
    for f in all_touching:
        x, i, j = f
        for (y, a), sign in edges(f):
            check(0 < y[0] < 16 and 0 < y[1] < 16)
        for a in (2, 3):
            g = wrap(reflected(f, a), lengths)
            check(g in all_touching and (g in weak) == (f in weak))
    for z, t in product((8, 24), repeat=2):
        # One formerly weak xt connector now has the full strength.
        f = ((10, 8, z+(1 if z == 8 else -1), t+(1 if t == 8 else -2)), 0, 3)
        check(f in full)
    print(len(weak), "soft faces per 32 x 32 period,",
          len(weak)//4, "per tile including the cap, strict support passed")
    return all_touching


def transverse_reflection(faces):
    lengths = 64, 64, 32, 32
    def spread(f, a, b):
        if a % 2:
            f = reflected(f, 0, 8)
        if b % 2:
            f = reflected(f, 1, 8)
        x, i, j = f
        return wrap((plus(x, (16*a, 16*b, 0, 0)), i, j), lengths)
    def census(fs):
        return Counter(spread(f, a, b) for f in fs for a, b in product(range(4), repeat=2))
    counts = census(faces)
    check(len(counts) == 16*len(faces) and all(n == 1 for n in counts.values()))
    # All transverse cross sections of C, including the perpendicular faces.
    section = {((x, y, 0, 0), i, j)
               for x, y, i, j in product(range(1, 16), range(1, 16), range(4), range(4))
               if i < j and x+(0 in (i, j)) < 16 and y+(1 in (i, j)) < 16}
    check(max(census(section).values()) == 1)
    # A face lying in x=0 would be cancelled twice, invalidating (48).
    check(max(census({((0, 8, 0, 0), 2, 3)}).values()) == 2)
    print("disjoint transverse deletions and shared-plane negative control passed")


def square_law():
    # Angular density: sin^2(t/2)/sin^2(t) = 1/(2+2 cos t).
    # Verify the two branches with rational cosines of the half-angle.
    for j in range(1, 512):
        u = F(j, 512)
        v = 2*u*u-1
        check(2*(-u)**2-1 == v)
        ratio = (1-u*u)/(1-v*v)
        check(ratio == 1/(2+2*v) and ratio >= F(1, 4))
        if 2-2*v <= 1:
            check(ratio <= 1)
        # Inverting a single Haar element instead would have uniform density.
        if u < F(1, 4):
            check(ratio > 4)
    # Polar normalizer: (2/pi) integral t^2 exp(-t^2/2) dt = sqrt(2/pi).
    check(F(2, 3) < 8**2)
    check(F(1, 8**3*16*2*8) == F(1, 2**17))
    check(40*17 == 680)
    check(F(1, 2)*(1+F(42, 8))**2 < 25)
    check(680+6+50 < 1024)
    check(1+39+3+1 == 44 and 44**3+1 < 2**24)
    print("511 rational squared-Haar checks, lower caps and residual costs passed")


def margins():
    # Throughout b>=2^p, log(b)/b^s decreases for s>=1/4.
    p = 32768
    check(128*16**4 == 2**23)
    check(2**24*p < 2**p)
    check(2**23*p <= min(2**(p-33), 2**(p//4-13)))
    check(54 < 2**6)
    check(44 < 2**(3*p//8))
    check((40*32+1) < 2**11 and 11+4*p < 2**(p//4-1))
    check(1048 <= p//8 and 1024 < p//2)
    check(F(2, 2**24)-F(1, 4) < -F(1, 8))
    check(F(2, 2**24)+2 <= 3)
    cost = -F(511, 512*8)+F(3, 512)+F(2*8192, 2**24)
    check(cost < -F(1, 16))
    check(2**(p-37) > 120 and 2**(p//4-13) > 120 and p//16 > 120)
    u = F(1, 2**120)
    check(u+512*(u+u)+u**16 < F(1, 16))
    check(u+u**16 < F(1, 16))
    print("full-threshold entropy, tails, cap ratios and endpoint margins passed")


if __name__ == "__main__":
    base["free_edge_certificate"]()
    transverse_reflection(periodic(tile()))
    square_law()
    margins()

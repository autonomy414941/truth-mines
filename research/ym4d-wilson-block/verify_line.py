"""Tests for the fixed spatial cross-section and long time cylinder.

Only reduced-width geometries are enumerated. All parameter margins are
rational or integer statements valid for the full analytic threshold.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("verify_sheet.py")))
check, add, plus, edges, reflected, wrap, tile, ring = (
    base[n] for n in ("check", "add", "plus", "edges", "reflected", "wrap", "tile", "ring"))


def array(data, width, rows):
    dims = (64*width,)*3 + (16*rows,)
    weights = {}
    counts, ends = Counter(), set()
    for z, t in product(range(width), range(rows)):
        rowfaces = set()
        for f, key in data.items():
            if z % 2:
                f = reflected(f, 2)
            if t % 2:
                f = reflected(f, 3)
            x, i, j = f
            g = wrap((plus(x, (8, 8, 8*width+8+16*z, 8+16*t)), i, j), dims)
            check(g not in weights)
            weights[g] = "h" if key == "h" else "b"
            rowfaces.add(g)
        counts.update({(wrap((x, i, i), dims)[0], i)
                       for g in rowfaces for (x, i), s in edges(g)})
    check(Counter(counts.values())[2] == 4*((width-1)*rows+width*rows))
    check(max(counts.values()) == 2)
    for z in (8*width, 24*width):
        for t in range(rows):
            ends.update(ring((8, 8, z, 8+16*t+(-4 if t % 2 == 0 else 4))))
    end_links = {(x, i) for x, i in counts if x[2] in (8*width, 24*width) and i != 2}
    check(ends == end_links and len(ends) == 8*rows)
    check(all(counts[e] == 1 for e in ends))
    for x, i in counts:
        for j in range(4):
            if i != j:
                for y in (x, add(x, j, -1)):
                    f = wrap((y, min(i, j), max(i, j)), dims)
                    weights.setdefault(f, "h")
    check(Counter(weights.values())["b"] == width*rows*203)
    for f, key in weights.items():
        check(weights[wrap(reflected(f, 3, 0), dims)] == key)
        check(weights[wrap(reflected(f, 3, 16), dims)] == key)
        for (x, i), sign in edges(f):
            check(0 < x[0] < 16 and 0 < x[1] < 16)
            check(8*width-1 <= x[2] <= 24*width+1)
    # Reflection continuing the array beyond the free end is NOT a symmetry.
    check(any(weights.get(wrap(reflected(f, 2, 8*width), dims)) != key
              for f, key in weights.items()))
    print(f"width {width}, rows {rows}, {len(ends)} dangling rim links,",
          f"{sum(v == 'h' for v in weights.values())} weakened faces, time reflection passed")


def reflect_word(word, cut, side):
    n = len(word)
    return tuple(word[i if ((i-cut) % n < n//2) == side else (2*cut-1-i) % n]
                 for i in range(n))


def all_words():
    total = 0
    for n in (2, 4, 8):
        for word in product(range(3), repeat=n):
            total += 1
            s, run = word, 1
            while run < n:
                left = reflect_word(s, run, False)
                right = reflect_word(s, run, True)
                check(Counter(left)+Counter(right) == Counter(s)+Counter(s))
                check(left[:2*run] == (word[0],)*(2*run))
                run *= 2
                s = left
            check(len(set(s)) == 1)
    print(total, "row words doubled to a constant, preserving pair multiplicities")


def constants():
    w = 2**44
    p = 32768
    # Reflection box and width. For log b <= b^s the critical ratio is
    # at b=2^p for s >=1/4, and log(2^p)<p.
    check(32*w == 2**49 and 64*w == 2**50)
    check(128*16**2*32*16 == 2**24)
    check(2**24*w*p <= min(2**(p-33), 2**(p//4-13)))
    check(2**26*p < 2**p)
    check(64*w-(16*w+3) > 32*w+2)
    # m<W/2 cannot fill either side of the open grid.
    check(w//2+1 < w)
    check(2**26//2-2**24 == 2**24)
    check(1296 < 2**11 and 2**(p-36) > 11)
    check(w//2**37 == 128)
    # 4WK exp(-128b) <= 4W exp(-96b) < u/2.
    check(4*w == 2**46 and 47 < 95*2**p)
    u = F(1, 2**100)
    check(F(648*4)*u**4/(1-16*324*4*u**4) < u/2)
    check(u+512*2*u+u**16 < F(1, 16) and 3*u+u**16 < F(1, 16))
    check(2-48*u > F(5, 4)**2)
    # 32 steps, 6 faces per site, defect <=2.
    check(32*6*2 == 384)
    check(F(384+2, 1)/(F(1, 2)-F(32, 2**12)) < 1024)
    check(4*4-32 == -16 and 3*F(22, 7)**2/11 < 4)
    check(4*F(1, 16)*F(15, 16)-4*(u+u**16) > F(1, 5))
    check(10*4*16*2 < w)
    print("fixed width, row costs, long cut tail, both times, spectral and block margins passed")


if __name__ == "__main__":
    data = tile()
    for w, k in ((2, 2), (3, 4), (4, 4)):
        array(data, w, k)
    all_words()
    constants()

"""Verify the integer drawing and the weighted Sylvester certificate."""
import argparse
import hashlib
import lzma
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations
from operator import itemgetter
from pathlib import Path

HERE = Path(__file__).resolve().parent
SEED_CROSSINGS = 771218714414
DRAWING_CROSSINGS = 771218576042
BOUND = Fraction(20992434880122061363340358739115389761,
                 55178041614182510784052722242100493921)
REFERENCE = Fraction(43317371729896, 113858494707069)


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def read_points(path):
    with lzma.open(path, "rt") as stream:
        n = int(next(stream))
        points = [tuple(map(int, line.split())) for line in stream]
    check(n == len(points) and all(len(p) == 2 for p in points), "invalid coordinate file")
    return points


def compare_rays(a, b):
    # These represent -x/(|x|+y) with a positive denominator.
    cross = a[1] * b[2] - b[1] * a[2]
    return (cross > 0) - (cross < 0)


def sweep(points, i):
    """Sort unoriented lines by angle in [0, pi); track the original ray sign."""
    px, py = points[i]
    rays = []
    for j, (x, y) in enumerate(points):
        if i == j:
            continue
        x, y = x - px, y - py
        sign = 1 if y > 0 or (y == 0 and x > 0) else -1
        x *= sign
        y *= sign
        den = abs(x) + y
        check(den > 0, "coincident points")
        num = -x
        rays.append(((num << 64) // den, num, den, j, sign))
    rays.sort(key=itemgetter(0))
    start = 0
    while start < len(rays):
        end = start + 1
        while end < len(rays) and rays[start][0] == rays[end][0]:
            end += 1
        if end > start + 1:
            group = sorted(rays[start:end], key=cmp_to_key(compare_rays))
            check(all(compare_rays(a, b) < 0 for a, b in zip(group, group[1:])),
                  "collinear triple")
            rays[start:end] = group
        start = end
    return rays


def arc_cost(imbalance, weight):
    return 3 * imbalance**2 - 2 * weight * abs(imbalance) + weight**2


def certificate(points, weights=None):
    n = len(points)
    check(n >= 4 and len(set(points)) == n, "expected at least four distinct points")
    weighted = weights is not None
    if weighted:
        check(len(weights) == n and min(weights) >= 0 and sum(weights) > 0,
              "invalid weights")
    ordered_squares = arc_total = 0
    for i in range(n):
        rays = sweep(points, i)
        delta = sum(row[4] for row in rays)
        if weighted:
            wi = weights[i]
            mass_delta = sum(sign * weights[j] for _, _, _, j, sign in rays)
            best = arc_cost(mass_delta, wi)
        for _, _, _, j, sign in rays:
            ordered_squares += (delta - sign)**2
            delta -= 2 * sign
            if weighted and wi:
                wj = weights[j]
                line = mass_delta - sign * wj
                arc_total += wi * wj * (3 * line**2 + wi**2 + wj**2)
                mass_delta -= 2 * sign * wj
                best = min(best, arc_cost(mass_delta, wi))
        if weighted:
            arc_total += wi**2 * best
    count, rem = divmod(ordered_squares - n * (n - 1) * (n - 2), 8)
    check(rem == 0, "nonintegral crossing count")
    return count, Fraction(arc_total, sum(weights)**4) if weighted else None


def det(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def brute_crossings(points):
    def opposite(a, b, c, d):
        return det(a, b, c) * det(a, b, d) < 0
    def cross(a, b, c, d):
        return opposite(a, b, c, d) and opposite(c, d, a, b)
    return sum(cross(a,b,c,d) or cross(a,c,b,d) or cross(a,d,b,c)
               for a, b, c, d in combinations(points, 4))


def self_test():
    shapes = [[(0,0),(6,0),(0,6),(1,1)], [(i, i*i) for i in range(13)],
              [(0,0),(1,0),(0,1),(1,1)], [(0,0),(3,1),(-2,4),(4,5),(2,-5)]]
    for points in shapes:
        check(certificate(points)[0] == brute_crossings(points), "direct crossing test")
        w = list(range(len(points)))
        for image in ([(x + 10**120 * y, y) for x,y in points],
                      [(-x,y) for x,y in points]):
            check(certificate(image,w) == certificate(points,w), "affine invariance")
        check(certificate(points, [1]+[0]*(len(points)-1))[1] == 1, "one arc")
        check(certificate(points, [3*a for a in w]) == certificate(points,w),
              "weight scale invariance")
    check(certificate(shapes[-1], [1, 1, 0, 0, 0])[1] == Fraction(1, 2),
          "two equal arcs")
    for bad in ([(1,1),(2,2),(3,3),(1,-1)], [(1,1),(2,2),(1,1),(1,-1)]):
        try:
            certificate(bad)
        except ValueError:
            continue
        raise ValueError("invalid drawing accepted")
    print("Small exact controls passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", help="run small controls only")
    parser.add_argument("--seed", type=Path, default=HERE / "seed.txt.xz")
    parser.add_argument("--drawing", type=Path, default=HERE / "drawing.txt.xz")
    parser.add_argument("--weights", type=Path, default=HERE / "weights.txt")
    parser.add_argument("--only", choices=("all", "seed", "drawing"), default="all",
                        help="verify both certificates (default), only seed+weights, or only drawing")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    old = q = count = None
    if args.only in ("all", "seed"):
        weights = list(map(int, args.weights.read_text().split()))
        seed_digest = "bbd1d62bc0c1594f2cce2c5d2e73668fd3e88d864d996527c81abf3b8b645307"
        with lzma.open(args.seed, "rb") as stream:
            check(hashlib.sha256(stream.read()).hexdigest() == seed_digest, "seed checksum")
        seed = read_points(args.seed)
        check(len(seed) == 2643, "wrong drawing size")
        old, q = certificate(seed, weights)
        check(old == SEED_CROSSINGS and q == BOUND, "seed or weights certificate mismatch")
        print(f"Published drawing: {old} crossings; weighted limit = {q}", flush=True)
    if args.only in ("all", "drawing"):
        drawing = read_points(args.drawing)
        check(len(drawing) == 2643, "wrong drawing size")
        count, _ = certificate(drawing)
        check(count == DRAWING_CROSSINGS, "finite certificate mismatch")
    if args.only == "all":
        check(count < old, "finite certificate mismatch")
        check(Fraction(380445, 10**6) < q < Fraction(380449075, 10**9) < REFERENCE,
              "reference comparison failed")
        check(REFERENCE - q > Fraction(112, 10**9), "improvement over Theorem 3")
        n = len(drawing)
        correction = 3 * n**3 - 7 * n**2 + Fraction(30 * n, 7)
        check((24 * old + correction) / n**4 == REFERENCE, "historical doubling bound")
        doubled = (24 * count + correction) / n**4
        check(q < doubled == Fraction(43317363981064, 113858494707069) < REFERENCE,
              "doubling bound from new drawing")
        print(f"New drawing: {count} crossings; improvement = {old-count}.")


if __name__ == "__main__":
    main()

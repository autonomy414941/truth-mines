"""Replay the weighted thirteen-block obstruction and affine-plane attainment."""
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import json

COLS = range(13)
FULL = (1 << 13) - 1
SIXES = tuple(m for m in range(FULL + 1) if m.bit_count() == 6)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def column_classes(rows):
    groups = [FULL]
    for row in rows:
        groups = [p for g in groups for p in (g & row, g & ~row) if p]
    return groups


def initial_segment(mask, group):
    omitted = group & ~mask
    return not omitted or (mask & group) < (omitted & -omitted)


def scalar_bounds():
    k = Fraction(27, 2)
    v = 2*k - 1
    pair = (k + 1) / 2
    single = (k + 3) / 4
    shared_four = 2*(k + 3) / 5
    five = 3*pair/2 + shared_four
    require(3*v > 5*k and 4*(v-k)**2 > 3*k*k, "five-block link test")
    require(13*k - 6*v == k+6 and v-13 == 13, "incidence budget")
    for h in range(5):
        require(h*max(single, Fraction(13, 2)-h) < v-13+h, "few heavy types")
    require(shared_four <= pair and five > pair + 3*k/4, "five-heavy dichotomy")
    require(Fraction(3, 2)+2*pair < 18 and five < 18 and 19-five > Fraction(3, 2),
            "heavy mass bounds")
    for a in range(8):
        needed = 2 + (a >= 2) + (a >= 6)
        maximum = {2: single, 3: pair, 4: 3*pair/2}[needed]
        require(maximum < Fraction(11, 2)+a, "heavy column demand")


def column_test(rows, candidates):
    pairs = [x & y for x, y in combinations(rows, 2)]
    good = [m for m in candidates if all((FULL ^ m) & p for p in pairs)]
    if len(good) < 6:
        return False, False
    demands = []
    for i in COLS:
        a = sum(r >> i & 1 for r in rows)
        needed = 2 + (a >= 2) + (a >= 6)
        if sum(m >> i & 1 for m in good) < needed:
            return False, True
        demands.append(needed)
    return sum(demands) <= 36, True


def check_profiles(overlap):
    # Normalize the first two rows; any exceptional pair takes these positions.
    first = 63
    second = (1 << overlap) - 1 | (((1 << (6 - overlap)) - 1) << 6)
    live_without_demands = 0

    def visit(rows, candidates):
        nonlocal live_without_demands
        if len(rows) == 7:
            survives, relaxed = column_test(rows, candidates)
            require(not survives, "surviving seven-row profile")
            live_without_demands += relaxed
            return 1
        classes = column_classes(rows)
        pairs = [x & y for x, y in combinations(rows, 2)]
        count = 0
        for mask in candidates:
            if any(not (mask & p) for p in pairs):
                continue
            if not all(initial_segment(mask, group) for group in classes):
                continue
            rest = [m for m in candidates if (m & mask).bit_count() == 3]
            # Unchosen low supports and all six heavy complements are distinct.
            if len(rest) >= 7 - len(rows) - 1 + 6:
                count += visit(rows + (mask,), rest)
        return count

    rows = (first, second)
    # Complements need only the intersection-size condition at this step.
    candidates = [m for m in SIXES if all((m & r).bit_count() == 3 for r in rows)]
    leaves = visit(rows, candidates)
    return leaves, live_without_demands


def verify_planes():
    planes = [{x for x in range(8) if (f & x).bit_count() % 2 == e}
              for f in range(1, 8) for e in range(2)]
    require(all(len(p) == 4 for p in planes), "plane size")
    triples = list(combinations(range(8), 3))

    def covers(points):
        return all(any(set(t) <= p for p in points) for t in triples)

    require(covers(planes) and not covers(planes[:-1]), "affine coverage controls")
    offsets = [(-1, -1, 0, 0, 0, 0, 0, 0), (0,)*8, (1, 1, 0, 0, 0, 0, 0, 0),
               (1, 1, 1, 0, 1, 0, 0, 0)]
    for residue, delta in enumerate(offsets):
        require(sum(delta) == 2*residue - 2, "affine total")
        require(max(sum(delta[x] for x in p) for p in planes) <= residue,
                "affine capacity")
    # Give the eight fibres ten points each, then restrict to the first 79.
    points = set(range(79))
    blocks = []
    for plane in planes:
        block = {x for x in points if x // 10 in plane}
        block.update(sorted(points - block)[:41 - len(block)])
        blocks.append(frozenset(block))
    require(len(set(blocks)) == 14 and all(len(block) == 41 for block in blocks),
            "incorrect sizes in the 79-point witness")
    supports = [sum(1 << j for j, block in enumerate(blocks) if x in block)
                for x in range(79)]
    covered = sum(bool(a & b & c) for a, b, c in combinations(supports, 3))
    require(covered == comb(79, 3) == 79_079, "uncovered triple in the 79-point witness")
    require(27 * 79 >= 52 * 41 and 27 * 77 < 52 * 40, "offset-three endpoint")

    bad = (1, 1, 1, 1, 0, 0, 0, 0)
    require(max(sum(bad[x] for x in p) for p in planes) > 3, "coplanar control")


def main():
    scalar_bounds()
    profiles = [check_profiles(overlap) for overlap in (3, 4)]
    require(profiles == [(26_880, 26_880), (60, 0)], "enumeration or relaxed control failed")
    verify_planes()
    data = Path(__file__).with_name("seventeen-point-covering.json")
    blocks = [set(b) for b in json.loads(data.read_text(encoding="utf-8"))]
    require(len(blocks) == 13 and all(len(b) == 9 and b <= set(range(1, 18)) for b in blocks),
            "invalid lower example")
    require(all(any(set(t) <= b for b in blocks) for t in combinations(range(1, 18), 3)),
            "uncovered triple in the lower example")
    print(f"52/27 excluded: {profiles[0][0]} ordinary and {profiles[1][0]} exceptional "
          f"leaves; {sum(r for _, r in profiles)} pass the relaxed control. "
          "All 79,079 triples verified in the 14-block construction. Affine lifts and 17/9 example verified.")


if __name__ == "__main__":
    main()

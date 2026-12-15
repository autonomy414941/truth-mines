"""Small exact checks for the Peierls argument and for verifier failure modes."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import Random
import subprocess
import sys


def require(condition, message="control check failed"):
    if not condition:
        raise RuntimeError(str(message))


def neighbors(p):
    x, y = p
    return ((x + 1, y), (x, y + 1), (x - 1, y), (x, y - 1))


def flood(start, allowed):
    found = {start}
    queue = deque([start])
    while queue:
        for q in neighbors(queue.popleft()):
            if q in allowed and q not in found:
                found.add(q)
                queue.append(q)
    return found


def gates(radius, occupied, counts):
    """Build every completed odd-star component with this occupied even set."""
    bound = radius + 2
    box = {(x, y) for x in range(-bound, bound + 1)
           for y in range(-bound, bound + 1)}
    inside = {p for p in box if abs(p[0]) + abs(p[1]) <= radius}
    free_evens = {p for p in inside if sum(p) % 2 == 0}
    vacant_evens = free_evens - occupied
    stars = {p for p in inside if sum(p) % 2 and set(neighbors(p)) <= vacant_evens}
    support = stars | {q for p in stars for q in neighbors(p)}
    while support:
        region = flood(next(iter(support)), support)
        support -= region
        exterior = flood((bound, bound), box - region)
        cycle = {}
        for u in region:
            for q in neighbors(u):
                if q not in exterior:
                    continue
                require(sum(q) % 2 and u in vacant_evens, "invalid boundary edge parity")
                dx, dy = q[0] - u[0], q[1] - u[1]
                adj = []
                for fx, fy in ((dy, -dx), (-dy, dx)):
                    v = (q[0] + fx, q[1] + fy)
                    a = q if v in region else u
                    adj.append((2*a[0] + fx, 2*a[1] + fy))
                mid = (u[0] + q[0], u[1] + q[1])
                cycle[mid] = (adj, q)
        path = [min(cycle)]
        prev = None
        while True:
            adj = cycle[path[-1]][0]
            nxt = adj[1] if adj[0] == prev else adj[0]
            if nxt == path[0]:
                break
            prev = path[-1]
            path.append(nxt)
            require(len(path) <= len(cycle), "contour walk exceeded cycle size")
        require(set(path) == set(cycle), "contour did not form a single cycle")
        area = sum(a[0]*b[1] - a[1]*b[0] for a, b in zip(path, path[1:] + path[:1]))
        if area < 0:
            path.reverse()
        n = len(path)
        turns = []
        leaves = defaultdict(set)
        for i, b in enumerate(path):
            a, c = path[i-1], path[(i+1) % n]
            cross = (b[0]-a[0])*(c[1]-b[1]) - (b[1]-a[1])*(c[0]-b[0])
            if not cross:
                continue
            turns.append((i, cross < 0))
            if cross < 0:
                q = cycle[b][1]
                candidates = set(neighbors(q)) - region
                require(len(candidates) == 1, "concave leaf must have unique blocker")
                e = candidates.pop()
                require(e in occupied and e in exterior, "concave blocker must be occupied exterior")
                require(q not in leaves[e], "duplicate concave leaf")
                leaves[e].add(q)
        counts["contours"] += 1
        counts["concaves"] += sum(map(len, leaves.values()))
        charge = 0
        reverse_charge = 0
        for j, (i, concave) in enumerate(turns):
            b = (turns[(j+1) % len(turns)][0] - i) % n
            a = (i - turns[j-1][0]) % n
            require(min(a, b) >= 2, "consecutive turns forbidden")
            require(
                (turns[(j+1) % len(turns)][1] == concave) == bool(b % 2),
                "turn parity rule violated",
            )
            if concave and b != 3:
                charge += 1 if a == b == 2 else 2
            if concave and a != 3:
                reverse_charge += 1 if a == b == 2 else 2
        require(max(charge, reverse_charge) <= 2*len(leaves), "charge exceeded distinct witnesses")
        for e, qs in leaves.items():
            k = len(qs)
            if k == 2:
                a, b = qs
                opposite = (a[0]+b[0], a[1]+b[1]) == (2*e[0], 2*e[1])
                counts["opposite" if opposite else "adjacent"] += 1
            elif k == 3:
                counts["triple"] += 1
        if sum(map(len, leaves.values())) > len(leaves):
            counts["failure of counting each concave in full"] += 1


def check_geometry():
    counts = Counter()
    evens = [(x, y) for x in range(-3, 4) for y in range(-3, 4)
             if abs(x)+abs(y) <= 3 and (x+y) % 2 == 0]
    for size in range(len(evens)+1):
        for chosen in combinations(evens, size):
            gates(3, set(chosen), counts)
    rng = Random(15071)
    radius = 7
    evens = [(x, y) for x in range(-radius, radius+1) for y in range(-radius, radius+1)
             if abs(x)+abs(y) <= radius and (x+y) % 2 == 0]
    for _ in range(2000):
        denom = rng.randrange(2, 9)
        gates(radius, {v for v in evens if rng.randrange(denom) == 0}, counts)
    for category in ("adjacent", "opposite", "triple",
                     "failure of counting each concave in full"):
        require(counts[category] > 0, f"missing geometry category: {category}")
    print(dict(sorted(counts.items())))


def check_shifted_window():
    """Move all four test windows in an example with holes near their corners."""
    for m in (1, 2, 3):
        radius = 12 + (m + 4) + 2
        box = {(x, y) for x in range(-radius-2, radius+3)
               for y in range(-radius-2, radius+3)}
        diamond = {v for v in box if abs(v[0])+abs(v[1]) <= radius}
        holes = {(a*(m+1), b*(m+1)) for a in (-1, 1) for b in (-1, 1)}
        occupied = {v for v in diamond if sum(v) % 2 and abs(v[0]) <= 12
                    and abs(v[1]) <= m+4 and not holes.intersection(neighbors(v))}
        occupied.update(v for v in box if sum(v) % 2 == 0
                        and not occupied.intersection(neighbors(v)))
        window = {v for v in diamond if max(map(abs, v)) <= m}
        stars = {v for v in diamond if sum(v) % 2
                 and not occupied.intersection(neighbors(v))}
        require({z for z in window if sum(z) % 2} <= stars, "window not odd-homogeneous")
        support = stars | {u for z in stars for u in neighbors(z)}
        region = flood((0, 0), support)
        hull = box - flood((radius+2, radius+2), box-region)
        require(window <= region and hull <= diamond, "hull escaped diamond")
        for dx, dy in neighbors((0, 0)):
            image = (occupied-hull) | {(x+dx, y+dy) for x, y in occupied & hull}
            image |= {(x, y) for x, y in hull if (x-dx, y-dy) not in hull}
            def homogeneous(centers, parity):
                return all(not image.intersection(neighbors(v)) for v in centers
                           if sum(v) % 2 == parity)
            moved = {(x+dx, y+dy) for x, y in window}
            require(homogeneous(moved, 0), "translated window failed homogeneity")
            require(
                not homogeneous(window, 0) and not homogeneous(window, 1),
                "fixed window unexpectedly homogeneous",
            )
    print("12 translated-window checks passed; all 12 fixed-window controls failed as expected")


def check_certificate(executable):
    lam = Fraction(949, 200)
    r, s = Fraction(90881, 100000), Fraction(77409, 50000)
    require(r*r >= lam/(1+lam) and s**4 < 1+lam, "parameter inequalities failed")
    require((r-Fraction(1, 100000))**2 < lam/(1+lam), "r sharpness check failed")
    require((s+Fraction(1, 100000))**4 >= 1+lam, "s sharpness check failed")
    from templates import check_word
    for word in ("0", "1", "2", "1001", "2002"):
        require(not check_word(word), f"word should not be excluded: {word}")
    require(check_word("001001001"), "word 001001001 should be excluded")
    for rate, expected in ((2000, 0), (1100, 1)):
        command = [str(Path(executable).resolve()), "12", "1", "1", str(rate),
                   "1000", "32", "30"]
        result = subprocess.run(command, capture_output=True, text=True, check=False)
        require(result.returncode == expected, f"unexpected exit for rate {rate}: {result}")
        require(
            ("accepted block" if expected == 0 else "inconclusive") in result.stdout,
            f"unexpected stdout for rate {rate}: {result.stdout}",
        )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 controls.py path-to-verify")
    check_certificate(sys.argv[1])
    check_geometry()
    check_shifted_window()

"""Validate a catalogue of impossible signed subwords of large Peierls contours."""

import sys
from pathlib import Path


def neighbors(point):
    x, y = point
    return {(x+1, y), (x-1, y), (x, y+1), (x, y-1)}


def all_escape(required, blocked):
    """Check reachability of the infinite component of the finite obstacle."""
    if required & blocked:
        return False
    if not blocked:
        return True
    xs, ys = zip(*blocked)
    west, east, south, north = min(xs), max(xs), min(ys), max(ys)
    pending = set(required)
    while pending:
        start = pending.pop()
        seen = {start}
        stack = [start]
        while stack:
            x, y = stack.pop()
            if x < west or x > east or y < south or y > north:
                break
            for v in neighbors((x, y)) - blocked - seen:
                seen.add(v)
                stack.append(v)
        else:
            return False
        pending.difference_update(seen)
    return True


def path_for(word):
    dx, dy = 1, 1
    path = [(0, 0), (1, 1)]
    for letter in word:
        if letter == "1":
            dx, dy = dy, -dx
        elif letter == "2":
            dx, dy = -dy, dx
        elif letter != "0":
            raise ValueError("invalid word")
        x, y = path[-1]
        path.append((x+dx, y+dy))
    return path


def possible(path, offset):
    inside = set()
    outside = set()
    crossed_odds = set()
    endpoints = []
    # Locate the interior endpoint using the left half-plane of each tangent.
    for i, (a, b) in enumerate(path):
        x, y = a+offset[0], b+offset[1]
        dx, dy = (1, 1) if i == 0 else (a-path[i-1][0], b-path[i-1][1])
        fx, fy = (-dy, 0) if x % 2 else (0, dx)
        if i+1 < len(path):
            vx, vy = path[i+1][0]-a, path[i+1][1]-b
            if vx*fy-vy*fx <= 0:
                return False
        u = ((x+fx)//2, (y+fy)//2)
        q = ((x-fx)//2, (y-fy)//2)
        inside.add(u)
        crossed_odds.add(q)
        endpoints.append((u, q))
    if len({(x+y) % 2 for x, y in inside}) != 1:
        return False
    for (u, q), (v, z) in zip(endpoints, endpoints[1:]):
        if u == v:
            outside.add((q[0]+z[0]-u[0], q[1]+z[1]-u[1]))
        elif q != z:
            return False

    forced_stars = set()
    for _ in range(4):
        if inside & outside:
            return False
        exterior_odds = crossed_odds | {q for e in outside for q in neighbors(e)}
        border = exterior_odds.intersection(q for u in inside for q in neighbors(u))
        old = (len(inside), len(outside), len(forced_stars))
        for q in border:
            possible_blockers = neighbors(q) - inside
            if not possible_blockers:
                return False
            if len(possible_blockers) == 1:
                outside.update(possible_blockers)
        new_inside = set()
        for u in inside:
            possible_stars = neighbors(u) - exterior_odds
            if not possible_stars:
                return False
            if len(possible_stars) == 1:
                z = next(iter(possible_stars))
                forced_stars.add(z)
                new_inside.update(neighbors(z))
        inside.update(new_inside)
        if old == (len(inside), len(outside), len(forced_stars)):
            break
    exterior_odds = crossed_odds | {q for e in outside for q in neighbors(e)}
    forced_stars.update(q for u in inside for q in neighbors(u) if neighbors(q) <= inside)
    interior = inside | forced_stars
    exterior = outside | exterior_odds
    return all_escape(interior, exterior) and all_escape(exterior, interior)


def check_word(word):
    if not word or set(word) == {"0"}:
        return False
    path = path_for(word)
    return all(not possible(path, offset) for offset in ((1, 0), (0, 1)))


def catalogue(filename):
    words = Path(filename).read_text().split()
    if not words or len(words) != len(set(words)):
        raise ValueError("expected a nonempty catalogue without duplicates")
    for word in words:
        if not check_word(word):
            raise ValueError(f"uncertified word {word}")
    return words


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 templates.py catalogue")
    words = catalogue(sys.argv[1])
    print(f"{len(words)} templates certified, maximum {max(map(len, words))} letters")

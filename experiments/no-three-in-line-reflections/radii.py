"""Shared exact checks on the orbit certificates and output of enumerate.cpp."""

from collections import defaultdict
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def expand(cover):
    return {(sx * x, sy * y) for a, b in cover for x, y in ((a, b), (b, a))
            for sx in (-1, 1) for sy in (-1, 1)}


def valid(points):
    return all((a - x) * (d - y) != (b - y) * (c - x)
               for (x, y), (a, b), (c, d) in combinations(points, 3))


def parse(n, fields):
    cover = tuple(tuple(map(int, field.split(","))) for field in fields)
    require(cover and cover == tuple(sorted(set(cover))), f"missing or repeated orbit at {n}")
    require(all(0 <= b <= a <= n // 2 and a > 0 for a, b in cover), f"invalid orbit at {n}")
    points = expand(cover)
    require(valid(points), f"collinear triple at {n} in {cover}")
    return cover, len(points)


def check_lower_bounds(claims):
    witnesses = defaultdict(set)
    for line in (HERE / "orbits.txt").read_text().splitlines():
        order, *fields = line.split()
        n = int(order)
        if n not in claims:
            continue
        cover, size = parse(n, fields)
        require(size == claims[n][0], f"wrong witness size at {n}")
        require(cover not in witnesses[n], f"duplicate witness at {n}")
        witnesses[n].add(cover)
    require(witnesses.keys() == claims.keys(), "missing orders")
    return witnesses


def brute_force(n):
    """Compare every subset of noncentral orbits without using radius constraints."""
    reps = [(a, b) for a in range(1, n // 2 + 1) for b in range(a + 1)]
    for k in range(len(reps) + 1):
        for cover in combinations(reps, k):
            points = expand(cover)
            if len(points) >= 2 * n - 6 and valid(points):
                yield cover


def check_exhaustion(output, witnesses, claims, controls):
    results = {}
    n = None
    for line in output.splitlines():
        if line.startswith("order "):
            n = int(line.split()[1])
            require(n not in results, f"duplicate order {n}")
            results[n] = {}
        else:
            cover, size = parse(n, line.split())
            require(2 * n - 6 <= size <= 2 * n - 2, f"unexpected size at {n}")
            require(cover not in results[n], f"repeated search result at {n}")
            results[n][cover] = size

    require(results.keys() == controls.keys() | claims.keys(), "wrong set of orders")
    for n in controls.keys() & {5, 9}:
        require(set(results[n]) == set(brute_force(n)), f"small-grid mismatch at {n}")

    for n, (target, count) in (controls | claims).items():
        covers = results[n]
        if count is None:
            # Orbit sizes are multiples of four, so every larger set must
            # have appeared in the search with at most one omitted radius.
            require(target == 2 * n - 10 and not covers, f"larger solution at {n}")
        else:
            require(max(covers.values(), default=0) == target, f"wrong optimum at {n}")
            best = {c for c in covers if covers[c] == target}
            require(len(best) == count, f"wrong number of maximizers at {n}")
            if n in claims:
                require(best == witnesses[n], f"census mismatch at {n}")
        print(f"order {n}: maximum {target}" + (f", count {count}" if count else ""))


def verify(claims, controls):
    witnesses = check_lower_bounds(claims)
    orders = " ".join(map(str, controls | claims))
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / "enumerate"
        subprocess.run(["g++", "-std=c++20", "-O3", "-march=native", "-fopenmp",
                        str(HERE / "enumerate.cpp"), "-o", str(binary)], check=True)
        output = subprocess.run([str(binary)], input=orders, text=True,
                                stdout=subprocess.PIPE, check=True).stdout
    check_exhaustion(output, witnesses, claims, controls)

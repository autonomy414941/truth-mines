"""Check all N=1 event intervals by enumerating the 64 configurations directly."""

from fractions import Fraction
from itertools import combinations, product
from math import ceil, floor, prod
from pathlib import Path
import subprocess
import sys


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def audit(executable, side, intensity):
    scale = 10**14
    denominator = 4
    x = floor(
        scale
        * Fraction(intensity, 1000)
        * Fraction(side, 1000) ** 2
        * Fraction(1732050807, 10**9)
        / 4
    )
    z = Fraction(scale - x + ceil(Fraction(x * x, 2 * scale)), scale)
    one_minus_z = 1 - z
    corners = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    tiles = [[(0, 0), corners[j], corners[(j + 1) % 6]] for j in range(6)]

    def adjacent(source, target):
        for (a, b), (c, d) in product(source, target):
            u, v = c + 1 - a, d + 1 - b
            if side**2 * (u * u + u * v + v * v) > 1000**2:
                return False
        return True

    entrances = [{j for j, t in enumerate(tiles) if adjacent(s, t)} for s in tiles]
    upper = [scale]
    for _ in tiles:
        upper.append(ceil(upper[-1] * z))
    bins = [denominator * (scale - upper[len(mask)]) // scale for mask in entrances]
    events = {v: [s for s in range(8) if v >> s & 1] for v in range(1, 255)}
    events = {
        v: atoms
        for v, atoms in events.items()
        if all((s | bit) in atoms for s in atoms for bit in (1, 2, 4))
    }
    require(len(events) == 18 and all(entrances), "unexpected event count or empty entrance")
    occupied = [set(c) for size in range(7) for c in combinations(range(6), size)]
    exact = {}
    for i, entrance in enumerate(entrances):
        joint = [Fraction(0)] * 8
        for config in occupied:
            if config.isdisjoint(entrance):
                continue
            weight = one_minus_z ** len(config) * z ** (6 - len(config))
            probabilities = [
                Fraction(max(bins[(j + r) % 6] for j in config), denominator)
                for r in (-1, 0, 1)
            ]
            for s in range(8):
                joint[s] += weight * prod(
                    p if s >> k & 1 else 1 - p for k, p in enumerate(probabilities)
                )
        hit = 1 - z ** len(entrance)
        require(sum(joint) == hit, f"joint probability sum mismatch: {sum(joint)} != {hit}")
        for v, atoms in events.items():
            gap = 8 * sum(joint[s] for s in atoms) - len(atoms) * hit
            exact[i, v] = gap * scale * denominator**3

    run = subprocess.run(
        [
            str(Path(executable).resolve()),
            "1",
            str(side),
            str(intensity),
            str(denominator),
            "--intervals",
        ],
        check=True,
        text=True,
        capture_output=True,
    )
    seen = set()
    for line in run.stdout.splitlines():
        kind, index, mask, low, high = line.split()
        key = int(index), int(mask)
        require(kind == "interval" and key not in seen, f"unexpected or duplicate interval line: {line}")
        require(
            int(low) <= exact[key] <= int(high),
            f"enclosure failure at {key}: {low} <= {exact[key]} <= {high}",
        )
        seen.add(key)
    require(seen == exact.keys(), "interval key set mismatch")
    return len(seen), min(exact.values()) > 0


if __name__ == "__main__":
    # A single shared child coin passes all three marginal checks but fails a union.
    correlated = {0: Fraction(1, 2), 7: Fraction(1, 2)}
    for bit in (1, 2, 4):
        require(
            sum(w for atom, w in correlated.items() if atom & bit) == Fraction(1, 2),
            "correlated marginal check failed",
        )
    require(
        sum(w for atom, w in correlated.items() if atom) < Fraction(7, 8),
        "correlated union check failed",
    )
    cases = [(270, 9000), (360, 9000), (360, 2250), (330, 1000)]
    outcomes = [audit(sys.argv[1], *case) for case in cases]
    require(
        {passed for _, passed in outcomes} == {False, True},
        f"expected both positive and negative outcomes, got {outcomes}",
    )
    print(
        f"Exact enumeration agrees on {sum(n for n, _ in outcomes)} event intervals "
        f"across {len(cases)} cases; positive and negative controls both exercised."
    )

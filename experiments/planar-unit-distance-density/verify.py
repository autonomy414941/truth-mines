#!/usr/bin/env python3
"""Verify a rational planar unit-distance density certificate."""

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from math import lcm
from pathlib import Path
import re

from flint import arb, ctx, fmpq


ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rational(value):
    require(isinstance(value, str) and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", value),
            "expected a rational string")
    return Fraction(value)


def square(term):
    a, b, c, d = term
    return (a*a + 3*b*b + 11*c*c + 33*d*d, 2*a*b + 22*c*d,
            2*a*c + 6*b*d, 2*a*d + 2*b*c)


def squared_distance(first, second):
    components = [square(tuple(a - b for a, b in zip(x, y))) for x, y in zip(first, second)]
    return tuple(sum(pair) for pair in zip(*components))


def subsets(mask, size):
    return tuple(i for i in range(size) if (mask >> i) & 1)


def has_isometry(first, second, distance):
    if len(first) != len(second):
        return False

    def match(image, remaining):
        if not remaining:
            return True
        vertex = first[len(image)]
        for choice in remaining:
            if all(distance[vertex][a] == distance[choice][b] for a, b in zip(first, image)):
                if match((*image, choice), remaining - {choice}):
                    return True
        return False

    return match((), frozenset(second))


def graph_and_atom_bound(cert, bound):
    vertices = cert["vertices"]
    n = len(vertices)
    require(1 <= n <= 23, "invalid graph size")
    require(all(len(point) == 2 and all(len(x) == 4 and all(type(v) is int for v in x)
                                       for x in point) for point in vertices),
            "invalid algebraic coordinates")
    distances = [[squared_distance(x, y) for y in vertices] for x in vertices]
    masks = [0] * n
    edges = 0
    for i, j in combinations(range(n), 2):
        require(distances[i][j] != ZERO, "duplicate graph vertex")
        if distances[i][j] == (144, 0, 0, 0):
            masks[i] |= 1 << j
            masks[j] |= 1 << i
            edges += 1

    linear = list(map(rational, cert["linear"]))
    require(len(linear) == n, "wrong number of vertex weights")
    pairs = [(i, j, rational(weight)) for i, j, weight in cert["pair_terms"]]
    require(all(type(i) is int and type(j) is int and 0 <= i < j < n for i, j, _ in pairs),
            "invalid pair")
    corrections = []
    for first, second, weight in cert["congruent_terms"]:
        require(all(type(m) is int and 0 <= m < (1 << n) for m in (first, second)),
                "congruent subset mask out of range")
        weight = rational(weight)
        if not weight:
            continue
        require(has_isometry(subsets(first, n), subsets(second, n), distances),
                f"noncongruent masks {first} and {second}")
        corrections.append((first, second, weight))

    # Each monomial indicates that a specified subset is contained in the atom.
    terms = defaultdict(Fraction)
    for i, weight in enumerate(linear):
        terms[1 << i] += weight
    for i, j, weight in pairs:
        terms[(1 << i) | (1 << j)] += weight
    for first, second, weight in corrections:
        terms[first] += weight
        terms[second] -= weight
    scale = lcm(bound.denominator, *(w.denominator for w in terms.values()))
    ceiling = int(bound * scale)
    integer_terms = [(mask, int(w * scale)) for mask, w in terms.items() if w]
    atoms = [0]
    for i, neighbors in enumerate(masks):
        atoms += [a | (1 << i) for a in atoms if not a & neighbors]
    worst = max(sum(w for m, w in integer_terms if m & a == m) for a in atoms)
    require(worst <= ceiling, f"atom maximum {Fraction(worst, scale)} exceeds {bound}")
    print(f"Atoms: {len(atoms)} independent subsets, {edges} unit edges, "
          f"{len(corrections)} congruences, slack {Fraction(ceiling - worst, scale)}", flush=True)

    coefficients = defaultdict(Fraction)
    coefficients[ZERO] = sum(linear)
    for i, j, weight in pairs:
        key = tuple(Fraction(x, 144) for x in distances[i][j])
        coefficients[key] += weight
    coefficients[ONE] += rational(cert["unit"])
    return coefficients


def add_cuts(coefficients, cuts):
    for cut in cuts:
        weight = rational(cut["weight"])
        require(weight >= 0, "negative Boolean-cut weight")
        points = [tuple(map(rational, point)) for point in cut["points"]]
        b = cut["b"]
        require(all(len(p) == 2 for p in points) and len(points) == len(b)
                and all(type(c) is int for c in b), "invalid Boolean cut")
        coefficients[ZERO] -= weight * sum(c * (c - 1) for c in b)
        for i, j in combinations(range(len(b)), 2):
            r2 = sum((s - t)**2 for s, t in zip(points[i], points[j]))
            coefficients[(r2, 0, 0, 0)] -= 2 * weight * b[i] * b[j]


def ball(value):
    q = Fraction(value)
    return arb(fmpq(q.numerator, q.denominator))


def check_bessel_envelopes():
    x = arb(4)
    j0, j1, j2, j3 = (x.bessel_j(k) for k in range(4))
    energy0 = 4 * (1 + 1 / (4*x*x)) * j0**2 + (j0/4 - 2*j1)**2
    energy2 = 4 * j2**2 + (j2/4 + j1 - j3)**2 / (1 - 15 / (4*x*x))
    require(energy0 < 1 and energy2 < 1, "Bessel envelopes not proved at 4")


def check_frequency(coefficients):
    check_bessel_envelopes()
    constant = ball(coefficients[ZERO] - 1)
    require(constant > 0, "Fourier limit is not above one")
    basis = (arb(1), arb(3).sqrt(), arb(11).sqrt(), arb(33).sqrt())
    terms = []
    for key, weight in sorted(coefficients.items()):
        if key == ZERO or weight == 0:
            continue
        squared_radius = sum(ball(v)*b for v, b in zip(key, basis))
        require(squared_radius > 0, "nonpositive squared radius")
        terms.append((squared_radius.sqrt(), ball(weight)))
    tail = 4
    while not constant > sum(abs(a) / (r*tail).sqrt() if r*tail >= 4 else abs(a)
                             for r, a in terms):
        tail *= 2
        require(tail <= 2**25, "no positive tail certified")

    @lru_cache(maxsize=8192)
    def value(t):
        return constant + sum(a * (r*ball(t)).bessel_j(0) for r, a in terms)

    @lru_cache(maxsize=8192)
    def curvature(t):
        total = arb(0)
        for r, a in terms:
            bound = arb(1)/2
            if r*t >= 4:
                bound = 1 / (r*t).sqrt()
            total += abs(a) * r*r * bound
        return total

    pending = [(Fraction(0), Fraction(tail))]
    count = 0
    while pending:
        lo, hi = pending.pop()
        a, b = value(lo), value(hi)
        require(not (a < 0 or b < 0), f"Fourier inequality fails at {lo} or {hi}")
        low_endpoint = min(a.lower(), b.lower())
        if low_endpoint > curvature(ball(lo)) * ball(hi - lo)**2 / 8:
            count += 1
            continue
        require(hi - lo > Fraction(1, 2**18), f"Fourier inequality unresolved on [{lo}, {hi}]")
        mid = (lo + hi) / 2
        pending.extend(((mid, hi), (lo, mid)))
    print(f"Fourier: {len(terms)} positive radii, {count} certified intervals, tail from {tail}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", nargs="?", type=Path,
                        default=Path(__file__).with_name("certificate.json"))
    args = parser.parse_args()
    ctx.prec = 128
    cert = json.loads(args.certificate.read_text())
    try:
        bound = rational(cert["bound"])
        require(0 < bound <= 1, "invalid density bound")
        coefficients = graph_and_atom_bound(cert, bound)
        add_cuts(coefficients, cert["cuts"])
        check_frequency(coefficients)
    except ValueError as exc:
        parser.exit(1, f"Rejected: {exc}\n")
    print(f"Verified m_1(R^2) <= {bound}.")


if __name__ == "__main__":
    main()

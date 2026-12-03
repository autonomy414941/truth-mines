#!/usr/bin/env python3
"""Exact reference for the accelerated colony functional V(seed).

This module shares no state encoding with the C++ verifier. A state is the
explicit frozenset of infected cells (filled columns included), exits are found
by scanning the four lattice neighbours of each cell, and every number is an
exact Fraction or int.

Three quantities are provided:

* exact_value: V(seed) as a Fraction, from
      V(A) = [theta*B(A)/(1+theta) + sum_children V(child)] / (theta + r).
* scheme_value: the integer the C++ verifier should print, recomputed with the
  same rounding rules on explicit sets (bit-exact replica of the scheme).
* monte_carlo: a direct simulation of first-passage growth with Exp(1) edge
  weights and the trailing fill, which checks the recursion itself.
"""

from __future__ import annotations

import argparse
import heapq
import math
import random
import sys
from fractions import Fraction
from functools import lru_cache


class Box:
    def __init__(self, L: int, R: int, H: int, D: int):
        if L < 0 or R < 0 or H < 1 or H % 2 == 0 or D < 1:
            raise ValueError("need L, R >= 0, odd H >= 1, D >= 1")
        self.L, self.R, self.H, self.D = L, R, H, D
        self.b = (H - 1) // 2
        self.cells = frozenset((x, y) for x in range(-L, R + 1) for y in range(-self.b, self.b + 1))

    @staticmethod
    def neighbours(cell):
        x, y = cell
        return ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1))

    def inner_neighbours(self, cell):
        return [v for v in self.neighbours(cell) if v in self.cells]

    def exit_abscissae(self, cell):
        """x coordinate of every lattice neighbour of `cell` outside the box."""
        return [v[0] for v in self.neighbours(cell) if v not in self.cells]

    def fill(self, infected, k):
        """Infect every box cell with x <= k - D."""
        return frozenset(infected | {c for c in self.cells if c[0] <= k - self.D})

    def seed(self):
        return self.fill(frozenset({(0, 0)}), 0)


def exit_weights(box: Box, s: Fraction):
    return {c: sum((s ** xo for xo in box.exit_abscissae(c)), Fraction(0)) for c in box.cells}


def leading(A) -> int:
    return max(x for x, _ in A)


def transitions(box: Box, A):
    """Each inside infection edge (u infected, v healthy) with its child set."""
    k = leading(A)
    for u in sorted(A):
        for v in box.inner_neighbours(u):
            if v not in A:
                child = A | {v}
                if v[0] > k:
                    child = box.fill(child, v[0])
                yield v, frozenset(child)


def exact_value(box: Box, theta: Fraction, s: Fraction) -> Fraction:
    w = exit_weights(box, s)
    sys.setrecursionlimit(max(10000, 10 * len(box.cells)))

    @lru_cache(maxsize=None)
    def V(A):
        B = sum((w[c] for c in A), Fraction(0))
        kids = [child for _, child in transitions(box, A)]
        if not kids:
            assert A == box.cells
            return B / (1 + theta)
        return (theta * B / (1 + theta) + sum((V(ch) for ch in kids), Fraction(0))) / (theta + len(kids))

    return V(box.seed())


def floor_log2(v: Fraction) -> int:
    assert v >= 1
    e = 0
    while Fraction(2) ** (e + 1) <= v:
        e += 1
    return e


def ceil_fraction(f: Fraction) -> int:
    return -((-f.numerator) // f.denominator)


def scheme_weights(box: Box, theta: Fraction, s: Fraction, S: int):
    """Per-level integer weights as the C++ verifier should compute them."""
    p, q = theta.numerator, theta.denominator
    w = exit_weights(box, s)
    D, H, b = box.D, box.H, box.b
    levels = []
    for k in range(box.R + 1):
        e = floor_log2(s ** k)
        unit = Fraction(S * p, p + q) / 2 ** e
        cell = []
        jmin = None
        for j in range(D):
            x = k - D + 1 + j
            for i in range(H):
                c = (x, i - b)
                if c in box.cells:
                    if jmin is None:
                        jmin = j
                    cell.append(ceil_fraction(unit * w[c]))
                else:
                    cell.append(0)
        filled = [c for c in box.cells if c[0] <= k - D]
        fill = ceil_fraction(unit * sum((w[c] for c in filled), Fraction(0)))
        levels.append({
            "k": k,
            "e": e,
            "jmin": jmin,
            "left_filled": jmin == 0 and (k - D) >= -box.L,
            "fill": fill,
            "cell": cell,
        })
    total = sum(w.values(), Fraction(0))
    terminal = ceil_fraction(Fraction(S * q, p + q) * total / 2 ** levels[-1]["e"])
    return levels, terminal


def scheme_value(box: Box, theta: Fraction, s: Fraction, S: int) -> int:
    """Integer upper bound of S*V(seed) with the verifier's rounding rules."""
    p, q = theta.numerator, theta.denominator
    levels, terminal = scheme_weights(box, theta, s, S)
    D, H, b = box.D, box.H, box.b
    sys.setrecursionlimit(max(10000, 10 * len(box.cells)))

    def energy(A, k):
        lv = levels[k]
        total = lv["fill"]
        for (x, y) in A:
            j = x - (k - D + 1)
            if j >= 0:
                total += lv["cell"][j * H + (y + b)]
        return total

    @lru_cache(maxsize=None)
    def W(A):
        if A == box.cells:
            return terminal
        k = leading(A)
        acc = 0
        r = 0
        for v, child in transitions(box, A):
            r += 1
            if v[0] > k:
                acc += W(child) << (levels[k + 1]["e"] - levels[k]["e"])
            else:
                acc += W(child)
        num = q * (energy(A, k) + acc)
        return -((-num) // (p + q * r))

    return W(box.seed())


def simulate_once(box: Box, theta: float, s: float, rng: random.Random) -> float:
    """One sample of the discounted exit sum for first-passage growth with
    i.i.d. Exp(1) edge weights and the immediate trailing fill."""
    T = {}
    weight = {}
    heap = []
    lead = [None]
    cells_sorted = sorted(box.cells)

    def edge(u, v):
        key = (u, v) if u < v else (v, u)
        if key not in weight:
            weight[key] = rng.expovariate(1.0)
        return weight[key]

    def infect(c, t):
        T[c] = t
        for v in box.inner_neighbours(c):
            if v not in T:
                heapq.heappush(heap, (t + edge(c, v), v))

    def infect_and_fill(c, t):
        infect(c, t)
        if lead[0] is None or c[0] > lead[0]:
            lead[0] = c[0]
            for f in cells_sorted:
                if f[0] <= lead[0] - box.D and f not in T:
                    infect(f, t)

    infect_and_fill((0, 0), 0.0)
    while heap:
        t, v = heapq.heappop(heap)
        if v not in T:
            infect_and_fill(v, t)
    total = 0.0
    for c in cells_sorted:
        for xo in box.exit_abscissae(c):
            total += s ** xo * math.exp(-theta * (T[c] + rng.expovariate(1.0)))
    return total


def monte_carlo(box: Box, theta: Fraction, s: Fraction, samples: int, seed: int):
    rng = random.Random(seed)
    th, sf = float(theta), float(s)
    xs = [simulate_once(box, th, sf, rng) for _ in range(samples)]
    mean = sum(xs) / samples
    var = sum((x - mean) ** 2 for x in xs) / (samples - 1)
    return mean, math.sqrt(var / samples)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--L", type=int, required=True)
    ap.add_argument("--R", type=int, required=True)
    ap.add_argument("--H", type=int, required=True)
    ap.add_argument("--D", type=int, required=True)
    ap.add_argument("--theta", required=True)
    ap.add_argument("--s", required=True)
    ap.add_argument("--scale", type=int, default=10 ** 12)
    ap.add_argument("--mc", type=int, default=0, help="Monte Carlo samples (0 = skip)")
    args = ap.parse_args(argv)
    box = Box(args.L, args.R, args.H, args.D)
    theta, s = Fraction(args.theta), Fraction(args.s)
    V = exact_value(box, theta, s)
    print(f"exact V(seed) = {V} ~ {float(V):.15g}")
    W = scheme_value(box, theta, s, args.scale)
    print(f"scheme integer = {W} (S = {args.scale}); upper bound {W / args.scale:.15g}")
    if args.mc:
        mean, se = monte_carlo(box, theta, s, args.mc, 12345)
        print(f"monte carlo = {mean:.6g} +- {se:.2g}")


if __name__ == "__main__":
    main()

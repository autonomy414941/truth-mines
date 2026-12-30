"""Exact stationary noncommuting fixture for the complete constraint generator."""

import sys
import subprocess
from pathlib import Path
from fractions import Fraction as F
from math import gcd
from starproof import require
from boxstar import Program, lower, tau
from starwalk import mul
import detours as dt

T = [(0, i, j, i * j) for i in [-1, 1] for j in [-1, 1]]


def comp(w):
    a = (1, 0, 0, 0)
    for b in w:
        a = mul(a, b)
    return a


def plaquette(p):
    x, y = tau(p)
    return comp([T[x], T[y]] * 2)


def instance(k):
    t, x = k
    if t == "s":
        return F(16, 9)
    if t == "a":
        return F(16, 9) ** 2
    if t == "v":
        w, z = map(plaquette, x)
        return F(sum(i * j for i, j in zip(w[1:], z[1:])), 81)
    if t == "d3":
        A, B, C = sorted(x, key=tau)
        U, V, W = map(plaquette, (A, C, B))
        w = comp([U, V, (W[0], -W[1], -W[2], -W[3])])
        return 1 - F(w[0], 9**3)
    if t == "three":
        return F(16, 9) * F(32, 3) ** 2
    if t == "loop":
        v = [next(iter(set(lower(a)) & set(lower(b)))) for a, b in zip(x[-1:] + x[:-1], x)]
        w = comp(
            [
                tuple(c * (1 if i < j else -1) for c in T[dt.axis(i, j)])
                for i, j in zip(v, v[1:] + v[:1])
            ]
        )
        return F(w[0], 3 ** (len(v) // 2))
    raise LookupError(k)


def psd(A):
    while A:
        h = A[0][0]
        require(h >= 0, "negative pivot")
        if not h:
            require(not any(A[0]), "nonzero null row")
            A = [r[1:] for r in A[1:]]
        else:
            A = [[h * z - r[0] * v for z, v in zip(r[1:], A[0][1:])] for r in A[1:]]
            g = gcd(*(z for r in A for z in r))
            if g > 1:
                A = [[z // g for z in r] for r in A]


def run(P):
    denom = 9**3
    X = {0: denom}
    for key, j in P.keys.items():
        x = denom * instance(key)
        require(x.denominator == 1, "degree")
        X[j] = x.numerator

    def val(t):
        return sum(X[i] * v for i, v in t.items())

    c, e, g, p, dom = P.package()
    require(all(a * denom <= X[j] <= b * denom for j, (a, b) in enumerate(dom)), "box")
    require(all(val(f) == 0 for f in e), "linear identity")
    require(all(val(f) >= 0 for f in g), "scalar test")
    for i, G in enumerate(p):
        psd([[val(f) for f in r] for r in G])
    print("tetrahedral fixture", len(dom) - 1, len(e), len(g), len(p), "PASS")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        for arg in ["face", "edge"]:
            subprocess.run(
                [sys.executable, "-B", "-O", "-W", "error", str(Path(__file__).resolve()), arg],
                check=True,
            )
    elif sys.argv[1] == "face":
        run(Program().setup(175, 180, 4, 3, cap=(11, 1)))
    else:
        from linkstar import configure, Link

        configure()
        run(Link().build(1050, 1100, 3, 2, 180))

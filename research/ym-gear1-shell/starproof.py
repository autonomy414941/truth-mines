"""Integer lower bound evaluation. Solver-free and safe under python3 -O."""

from fractions import Fraction
from boxstar import Program


def require(ok, info):
    if not ok:
        raise ValueError(info)


def remove(v, n, row):
    if n:
        for i, z in row.items():
            v[i] -= n * z


def split(pr, data):
    c, e, g, p, b = pr
    scale, L, S = data
    require(type(scale) == int and scale > 0, "scale")
    v = [c.get(i, 0) * scale**2 for i in range(len(b))]
    for k, X in S:
        require(type(k) == int and 0 <= k < len(p), "matrix index")
        G = p[k]
        d = len(G)
        require(all(len(x) == d and all(type(a) == int for a in x) for x in X), "Gram factors")
        for i in range(d):
            for j in range(i + 1):
                u = sum(x[i] * x[j] for x in X)
                remove(v, u * (1 if i == j else 2), G[i][j])
    return v


def check(pr, data):
    c, e, g, p, b = pr
    scale, L, S = data
    v = split(pr, data)
    lin = e + g
    for i, z in L:
        require(type(i) == type(z) == int and 0 <= i < len(lin), "multiplier")
        require(i < len(e) or z >= 0, "negative multiplier")
        remove(v, z, lin[i])
    require(all(type(x) == int for x in v), "integral coefficients")
    return Fraction(sum(min(lo * x, hi * x) for x, (lo, hi) in zip(v, b)), scale * scale)

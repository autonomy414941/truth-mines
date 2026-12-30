"""Finite rational checks for primitive-lifts. No third-party packages."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb


def need(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def add(vector, source, factor):
    for i, a in source.items():
        value = vector.get(i, 0) + a * factor
        if value:
            vector[i] = value
        else:
            vector.pop(i, None)


def reduce_vector(column, pivots):
    v = column.copy()
    for p in sorted(pivots):
        if p in v:
            add(v, pivots[p], -v[p])
    return v


def eliminate(columns):
    pivots = {}
    for v in columns:
        v = v.copy()
        while v:
            i = min(v)
            if i not in pivots:
                pivots[i] = {k: Fraction(x, v[i]) for k, x in v.items()}
                break
            add(v, pivots[i], -v[i])
    return pivots


def wedge(indices):
    if len(set(indices)) < len(indices):
        return {}
    sign = (-1)**sum(a > b for a, b in combinations(indices, 2))
    return {tuple(sorted(indices)): sign}


# e_0,...,e_2,f_0,...,f_2. Directions indexed by upper-triangular pairs.
tangent = tuple((i, j) for j in range(3) for i in range(j+1))
theta = {(i, i+3): 1 for i in range(3)}


def theta_times(a):
    out = {}
    for u in theta:
        add(out, wedge(u + (a,)), 1)
    return out


def higgs(v, pair):
    out = {}
    for u, coeff in v.items():
        for k, index in enumerate(u):
            if index in pair:
                y = 3 + sum(pair) - index
                add(out, wedge(u[:k] + (y,) + u[k+1:]), coeff)
    return out


trace = eliminate(theta_times(a) for a in range(6))
basis = tuple(u for u in combinations(range(6), 3) if u not in trace)


def degree(u):
    return sum(a < 3 for a in u)


def check_genus():
    need(len(trace) == 6, "trace")
    need([sum(degree(u) == i for u in basis) for i in range(4)] == [1, 6, 6, 1],
         "primitive Hodge numbers")
    for x in tangent:
        need(not higgs(theta, x), "symplectic")
        for v in trace.values():
            need(not reduce_vector(higgs(v, x), trace), "trace preservation")
        for u in basis:
            for y in tangent:
                need(higgs(higgs({u: 1}, x), y) == higgs(higgs({u: 1}, y), x),
                     "commutation")
    print("genus 3: symplectic, trace, Hodge numbers and commutators OK")


@lru_cache(None)
def move(u, d):
    return reduce_vector(higgs({u: 1}, tangent[d]), trace)


def tensor_degree(us):
    return sum(degree(u) for u in us)


def differential(s, j, r):
    """Yield columns in K^r(j,V^tensor s) using the full 6s-dimensional tangent."""
    space = range(6*s)
    for us in product(basis, repeat=s):
        if tensor_degree(us) != j-r:
            continue
        for form in combinations(space, r):
            col = {}
            for d in space:
                if d in form:
                    continue
                i, local = divmod(d, 6)
                sign = (-1)**sum(e < d for e in form)
                larger = tuple(sorted((d,) + form))
                for v, a in move(us[i], local).items():
                    new = us[:i] + (v,) + us[i+1:]
                    col[larger, new] = sign*a
            yield col


@lru_cache(None)
def rank(s, j, r):
    return 0 if r < 0 else len(eliminate(differential(s, j, r)))


def h(s, j, r):
    dim = comb(6*s, r) * sum(tensor_degree(us) == j-r
                              for us in product(basis, repeat=s))
    lhs, rhs = rank(s, j, r-1), rank(s, j, r)
    value = dim-lhs-rhs
    print(f"factors {s}, j={j}, r={r}: {dim} - {lhs} - {rhs} = {value}")
    return value


def check_complex():
    need(h(1, 1, 0) == 0, "injectivity")
    need(h(1, 2, 1) == 15, "quartics")
    need(h(2, 3, 1) == 0, "denominator")
    need(h(2, 4, 2) == 15**2, "product")


def check_exceptional(t):
    # Independent monomials h^j c_{t-k-j}. The coefficient at j=t-k
    # has c_0=1. Compute all w_k once with lambda=1.
    w = {t: {0: 1}}
    for k in range(t, 1, -1):
        w[k-1] = {0: 1}
        add(w[k-1], {j+1: a for j, a in w[k].items()}, -1)
    # Now multiply the exceptional sum by h using the excess formula.
    coeff = {k: {0: -1} for k in range(2, t+1)}
    for k in range(1, t+1):
        if k < t:
            add(coeff[k+1], w[k], 1)
        if k > 1:
            add(coeff[k], {j+1: a for j, a in w[k].items()}, 1)
        need(w[k] == {j: (-1)**j for j in range(t-k+1)}, (t, k))
    need(not any(coeff.values()), ("excess", t))


def base_rank(t):
    # On K: 1,x,...,x^3 times 1,y,...,y^3, and 4096 strings in
    # degrees 1 through 5. On Q^{2b} add one middle plane if b>0.
    b = t-3
    k = [sum(i+j == r for i in range(4) for j in range(4))
         + 4096*(0 < r < 6) for r in range(7)]
    q = [1 + (b > 0 and r == b) for r in range(2*b+1)]

    def dim(r):
        return sum(n*q[r-i] for i, n in enumerate(k) if 0 <= r-i < len(q))

    need(all(dim(r) == dim(2*t-r) for r in range(t+1)), ("duality", t))
    primitive = dim(t)-dim(t-1)
    need(primitive == 1 + (1 <= b <= 3) + 4096*(b == 2), ("rank", t))
    return primitive


def main():
    check_genus()
    check_complex()
    ranks = []
    for t in range(3, 51):
        check_exceptional(t)
        ranks.append(base_rank(t))
    print("t=3..50: exceptional elimination OK, primitive base ranks",
          ranks[:5], "then", ranks[-1])


if __name__ == "__main__":
    main()

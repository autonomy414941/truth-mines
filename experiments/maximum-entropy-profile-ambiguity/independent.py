#!/usr/bin/env python3
"""Exact checker for maximum-entropy completion examples (Python 3 stdlib only).

Sources are finite laws on n-tuples of symbols with positive integer weights,
so every probability is an exact rational.  Entropies are exact reals
sum_p c_p * log2(p) over primes p with rational c_p (class Bits).  The log2
values of distinct primes are linearly independent over Q, so equal Bits
means equal real numbers.  Marginals always keep projection multiplicities.

Certificate for the maximum-entropy completion of the marginals of P on a
hypergraph E:
  every law D with D_e = P_e for all e in E is supported on the natural join J
  of the projected supports.  If a flag g is a function of x_e on J for some
  e in E, D gives g the same law as P, hence
      H(D) <= H(g) + sum_f P(g = f) * log2 |J_f|,   J_f = {x in J : g(x) = f}.
  Q = P(g = f) / |J_f| on J_f attains this bound. So if Q reproduces every edge
  marginal exactly (values and multiplicities), Q is the unique maximiser.
  For constant g, Q is uniform on J.
A second, independent certificate covers two edges e1, e2 that cover every
vertex: the fitted join P_e1 * P_e2 / P_s (s = e1 & e2) is feasible, and every
feasible D satisfies H(D) <= H(e1) + H(e2) - H(s).
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from operator import itemgetter

TALLY, FAILED = {}, []


def check(section, ok, what):
    """Count one exact check."""
    passed, total = TALLY.get(section, (0, 0))
    TALLY[section] = (passed + bool(ok), total + 1)
    if not ok:
        FAILED.append(f"[{section}] {what}")


# ------------------------------------------------------------ exact entropy
@lru_cache(maxsize=None)
def factor(n):
    """Prime factorisation of a positive integer as ((p, e), ...)."""
    out, d = [], 2
    while d * d <= n:
        e = 0
        while n % d == 0:
            n, e = n // d, e + 1
        if e:
            out.append((d, e))
        d += 1
    if n > 1:
        out.append((n, 1))
    return tuple(out)


class Bits:
    """Exact real number sum_p c[p] * log2(p), p prime, c[p] rational."""

    def __init__(self, coeffs=()):
        self.c = {p: Fraction(v) for p, v in dict(coeffs).items() if v != 0}

    def __add__(self, other):
        c = dict(self.c)
        for p, v in as_bits(other).c.items():
            c[p] = c.get(p, 0) + v
        return Bits(c)

    __radd__ = __add__

    def __neg__(self):
        return Bits({p: -v for p, v in self.c.items()})

    def __sub__(self, other):
        return self + (-as_bits(other))

    def __mul__(self, r):
        r = Fraction(r)
        return Bits({p: v * r for p, v in self.c.items()})

    __rmul__ = __mul__

    def __eq__(self, other):
        if not isinstance(other, (Bits, int, Fraction)):
            return NotImplemented
        return self.c == as_bits(other).c

    def __hash__(self):
        return hash(frozenset(self.c.items()))

    def __str__(self):
        if set(self.c) <= {2}:
            return str(self.c.get(2, 0))
        terms = [str(self.c[2])] if 2 in self.c else []
        for p in sorted(self.c):
            if p != 2:
                v = self.c[p]
                terms.append(("" if v == 1 else f"{v}*") + f"log2({p})")
        return " + ".join(terms).replace("+ -", "- ")

    __repr__ = __str__


def as_bits(x):
    """A rational number of bits (or Bits) as Bits."""
    return x if isinstance(x, Bits) else Bits({2: Fraction(x)})


def lg(q):
    """Exact log2 of a positive rational."""
    q = Fraction(q)
    c = Counter()
    for p, e in factor(q.numerator):
        c[p] += e
    for p, e in factor(q.denominator):
        c[p] -= e
    return Bits(c)


def hbin(p):
    """Binary entropy h(p) in bits, exact."""
    p = Fraction(p)
    return sum((q * lg(1 / q) for q in (p, 1 - p) if q), Bits())


def entropy(m, total):
    """H = log2 t - sum_y (m_y / t) log2 m_y from multiplicities m_y (sum t)."""
    h = lg(total)
    for mult, k in Counter(m.values()).items():
        h = h - lg(mult) * Fraction(k * mult, total)
    return h


# ------------------------------------------------------------- finite laws
def getter(T):
    """x -> x_T as a tuple."""
    if not T:
        return lambda x: ()
    if len(T) == 1:
        i = T[0]
        return lambda x: (x[i],)
    return itemgetter(*T)


def subsets(n):
    return [T for r in range(1, n + 1) for T in combinations(range(n), r)]


class Dist:
    """Finite law on n-tuples with positive integer weights."""

    def __init__(self, weights):
        self.w = {x: int(v) for x, v in weights.items() if v}
        self.total = sum(self.w.values())
        self.n = len(next(iter(self.w)))

    @classmethod
    def from_probs(cls, probs):
        den = 1
        for q in probs.values():
            den = den * q.denominator // gcd(den, q.denominator)
        return cls({x: q * den for x, q in probs.items()})

    def marginal(self, T):
        """Projection multiplicities (summed weights) on coordinates T."""
        f, m = getter(T), {}
        for x, v in self.w.items():
            y = f(x)
            m[y] = m.get(y, 0) + v
        return m

    def same_law(self, other):
        return same_counts(self.w, self.total, other.w, other.total)


def same_counts(m1, t1, m2, t2):
    """Exact equality of the laws m1/t1 and m2/t2 (values and multiplicities)."""
    return set(m1) == set(m2) and all(m1[y] * t2 == m2[y] * t1 for y in m1)


def profile(D):
    """Exact entropy of every nonempty set of positions."""
    return {T: entropy(D.marginal(T), D.total) for T in subsets(D.n)}


def quasi_uniform(D):
    """Every projection, including the full tuple, has constant multiplicity."""
    return all(len(set(D.marginal(T).values())) == 1 for T in subsets(D.n))


def relabel(D, mapping):
    """Law of (x[mapping[0]], x[mapping[1]], ...)."""
    w = Counter()
    for x, v in D.w.items():
        w[tuple(x[i] for i in mapping)] += v
    return Dist(w)


# ------------------------------------------------- join and certificates
def natural_join(n, rels):
    """All n-tuples whose projection on every edge e lies in rels[e]."""
    dom = [set() for _ in range(n)]
    for e, rows in rels.items():
        for r in rows:
            for i, v in zip(e, r):
                dom[i].add(v)
    if not all(dom):
        raise ValueError("hypergraph does not cover every vertex")
    doms = [sorted(d) for d in dom]
    closing = [[(getter(e), rels[e]) for e in rels if max(e) == i] for i in range(n)]
    out, cur = [], []

    def extend():
        i = len(cur)
        if i == n:
            out.append(tuple(cur))
            return
        for v in doms[i]:
            cur.append(v)
            if all(f(cur) in rows for f, rows in closing[i]):
                extend()
            cur.pop()

    extend()
    return out


def is_function(J, e, g):
    """g(x) depends only on x_e for x in J."""
    f, seen = getter(e), {}
    return all(seen.setdefault(f(x), g(x)) == g(x) for x in J)


def completion(D, edges, flag=None):
    """Maximum-entropy completion of D's marginals on `edges` (see module doc).

    Returns (Q, J, bound). Q is None when the flag-blocked uniform candidate on
    the join J does not reproduce every edge marginal exactly."""
    g = flag or (lambda x: 0)
    margs = {e: D.marginal(e) for e in edges}
    J = natural_join(D.n, {e: set(m) for e, m in margs.items()})
    pinned = any(is_function(J, e, g) for e in edges)
    law = Counter()
    for x, v in D.w.items():
        law[g(x)] += v
    block = Counter(g(x) for x in J)
    bound = entropy(law, D.total) + sum(
        (Fraction(v, D.total) * lg(block[f]) for f, v in law.items()), Bits())
    Q = Dist.from_probs({x: Fraction(law[g(x)], D.total * block[g(x)])
                         for x in J if law[g(x)]})
    exact = all(same_counts(Q.marginal(e), Q.total, margs[e], D.total) for e in edges)
    return (Q if pinned and exact else None), J, bound


def fitted_chain(D, e1, e2):
    """Fitted join Q = P_e1 * P_e2 / P_s for two edges covering all vertices."""
    s = tuple(sorted(set(e1) & set(e2)))
    m1, m2, ms = D.marginal(e1), D.marginal(e2), D.marginal(s)
    g1, g2, gs = getter(e1), getter(e2), getter(s)
    J = natural_join(D.n, {e1: set(m1), e2: set(m2)})
    Q = Dist.from_probs({x: Fraction(m1[g1(x)] * m2[g2(x)], ms[gs(x)] * D.total) for x in J})
    bound = entropy(m1, D.total) + entropy(m2, D.total) - entropy(ms, D.total)
    return Q, J, bound


def certify(sec, name, D, edges, expected, flag=None):
    """Certified completion. Checks the support, the entropy bound, and the whole profile."""
    Q, J, bound = completion(D, edges, flag)
    check(sec, Q is not None, f"{name}: join candidate has exactly the given marginals")
    if Q is None:
        return None, J, None
    out = profile(Q)
    check(sec, set(D.w) <= set(J) and set(J) == set(Q.w), f"{name}: supp(P) inside J = supp(Q)")
    check(sec, out[tuple(range(D.n))] == bound, f"{name}: H(Q) equals the entropy bound")
    check(sec, out == expected, f"{name}: completion profile")
    return Q, J, out


# ----------------------------------------------------------------- sources
BITS3 = list(product((0, 1), repeat=3))


def L_map(x, y, z):
    return ((x, y), (y, z), (z, x))


def R_map(x, y, z):
    return ((z, x), (z, y), (z, x ^ y))


def R_int_map(x, y, z):
    """Wrong reading of R: x + y as an integer in {0, 1, 2} instead of XOR."""
    return ((z, x), (z, y), (z, x + y))


def push(f):
    """Law of f(x, y, z) for three fair independent bits."""
    return Dist(Counter(f(*u) for u in BITS3))


def flagged(p):
    """Shared flag F ~ Bernoulli(p) in every symbol; F = 0 -> L, F = 1 -> R."""
    w = Counter()
    for u in BITS3:
        w[tuple((0,) + s for s in L_map(*u))] += p.denominator - p.numerator
        w[tuple((1,) + s for s in R_map(*u))] += p.numerator
    return Dist(w)


def flag_of(x):
    return x[0][0]


S3, S4 = subsets(3), subsets(4)
TOP3, TOP4 = (0, 1, 2), (0, 1, 2, 3)
TRI = ((0, 1), (0, 2), (1, 2))
CYCLE = ((0, 1), (1, 2), (2, 3), (0, 3))
FACETS = tuple(combinations(range(4), 3))
DUP = (0, 1, 2, 0)


def prof3(*vals):
    """Profile from values listed in the order 1 2 3 12 13 23 123."""
    return {T: as_bits(v) for T, v in zip(S3, vals)}


IN3 = prof3(2, 2, 2, 3, 3, 3, 3)
TRI_OUT = {"L": prof3(2, 2, 2, 3, 3, 3, 3), "R": prof3(2, 2, 2, 3, 3, 3, 4)}


def path_out(name, missing):
    """Expected completion profile for the path that misses pair `missing`."""
    if name == "R":
        return prof3(2, 2, 2, 3, 3, 3, 4)
    out = dict(IN3)
    out[missing] = out[TOP3] = as_bits(4)
    return out


def lift(base, mapping):
    """Profile of relabel(., mapping) from a base profile."""
    return {T: base[tuple(sorted({mapping[v] for v in T}))] for T in S4}


def opposite(v):
    return tuple(i for i in range(4) if i != v)


def split(D, k, a, b):
    """Replace symbol k (in F2^2) by additive shares: s at vertex a, x_k + s at b."""
    plain = [v for v in range(4) if v not in (a, b)]
    rest = [i for i in range(3) if i != k]
    w = Counter()
    for x, v in D.w.items():
        for s in product((0, 1), repeat=2):
            y = [None] * 4
            y[a], y[b] = s, tuple(si ^ xi for si, xi in zip(s, x[k]))
            for pos, i in zip(plain, rest):
                y[pos] = x[i]
            w[tuple(y)] += v
    return Dist(w)


def split_profile(base, k, a, b):
    """Profile of split(., k, a, b) from the base profile. A single share is
    uniform and independent of everything else; together the shares carry x_k."""
    sym = dict(zip([v for v in range(4) if v not in (a, b)],
                   [i for i in range(3) if i != k]))
    out = {}
    for T in S4:
        syms = {sym[v] for v in T if v in sym}
        shares = len({a, b} & set(T))
        if shares == 2:
            syms.add(k)
        h = base[tuple(sorted(syms))] if syms else Bits()
        out[T] = h + (2 if shares == 2 else 2 * shares)
    return out


# -------------------------------------------------------------- printing
def label(T):
    return "".join(str(i + 1) for i in T)


def elabel(edges):
    return ",".join(label(e) for e in edges)


def width(T):
    return max(4, len(T) + 2)


def head(n):
    return " " * 28 + "".join(f"{label(T):>{width(T)}}" for T in subsets(n))


def row(title, P, n):
    return f"  {title:<26}" + "".join(f"{str(P[T]):>{width(T)}}" for T in subsets(n))


# ------------------------------------------------------------- n = 3 tests
def n3_sources():
    sec = "n=3 sources"
    src = {"L": push(L_map), "R": push(R_map)}
    print(head(3))
    for name, D in src.items():
        P = profile(D)
        check(sec, D.total == 8 and len(D.w) == 8, f"{name}: 8 equiprobable outcomes")
        check(sec, quasi_uniform(D), f"{name}: quasi-uniform")
        for T in S3:
            check(sec, P[T] == lg(len(D.marginal(T))), f"{name} {label(T)}: H = log2 #projection")
        check(sec, P == IN3, f"{name}: input profile")
        print(row(f"{name} input", P, 3))
    check(sec, profile(src["L"]) == profile(src["R"]), "L and R: identical input profiles")
    return src


def n3_triangle(src):
    sec = "n=3 triangle 12,13,23"
    tri, outs, size = {}, {}, {}
    for name, D in src.items():
        Q, J, out = certify(sec, f"{name} triangle", D, TRI, TRI_OUT[name])
        tri[name], outs[name], size[name] = Q, out, len(J)
        if out:
            print(row(f"{name} out triangle", out, 3))
    check(sec, size == {"L": 8, "R": 16}, "join sizes 8 (L) and 16 (R)")
    check(sec, tri["L"] is not None and tri["L"].same_law(src["L"]), "L: completion is L itself")
    check(sec, tri["R"] is not None and not tri["R"].same_law(src["R"]), "R: completion differs from R")
    check(sec, outs["L"] != outs["R"], "same input profile, different completion profiles")
    return tri


def n3_paths(src, tri):
    sec = "n=3 paths (triangle minus one edge)"
    laws = {}
    for m in TRI:
        edges = tuple(e for e in TRI if e != m)
        tag = f"{elabel(edges)} (-{label(m)})"
        outs = {}
        for name, D in src.items():
            Q, _, out = certify(sec, f"{name} {tag}", D, edges, path_out(name, m))
            if Q is None:
                continue
            F, _, bound = fitted_chain(D, *edges)
            check(sec, F.same_law(Q), f"{name} {tag}: fitted join = uniform join")
            check(sec, out[TOP3] == bound, f"{name} {tag}: H = H(e1) + H(e2) - H(e1&e2)")
            check(sec, (tri[name] is not None and Q.same_law(tri[name])) == (name == "R"),
                  f"{name} {tag}: equals the triangle completion only for R")
            laws[name, m], outs[name] = Q, out
            print(row(f"{name} out {tag}", out, 3))
        check(sec, len(outs) == 2 and outs["L"][TOP3] == outs["R"][TOP3] == 4,
              f"{tag}: equal tops 4 (acyclic: top fixed by the input profile)")
        check(sec, len(outs) == 2 and {T for T in S3 if outs["L"][T] != outs["R"][T]} == {m},
              f"{tag}: L/R completions differ exactly on the missing pair")
    return laws


def n3_negative(src):
    sec = "n=3 negative controls"
    # (a) exact projection multiplicities, not support sizes
    D0 = Dist({(0, 0, 0): 1, (0, 0, 1): 1, (1, 0, 0): 1})
    h1 = profile(D0)[(0,)]
    check(sec, not quasi_uniform(D0), "D0 is not quasi-uniform")
    check(sec, h1 == hbin(Fraction(1, 3)), "D0: H(X1) = h(1/3) from multiplicities")
    check(sec, h1 != lg(len(D0.marginal((0,)))), "D0: log2 #projection differs from H(X1)")
    print(f"  D0 = uniform on {{000,001,100}}: H(X1) = {h1}, log2 #projection = 1")

    # (b) raw join support vs fitted join on the path 12,23
    path = ((0, 1), (1, 2))
    Q, J, _ = completion(D0, path)
    U = Dist({x: 1 for x in J})
    check(sec, Q is None, "D0: uniform join fails the exact marginal test")
    check(sec, all(set(U.marginal(e)) == set(D0.marginal(e)) for e in path),
          "D0: uniform join has the same marginal supports")
    check(sec, not all(same_counts(U.marginal(e), U.total, D0.marginal(e), D0.total) for e in path),
          "D0: uniform join has different marginal multiplicities")
    F, _, bound = fitted_chain(D0, *path)
    hF = entropy(F.w, F.total)
    check(sec, all(same_counts(F.marginal(e), F.total, D0.marginal(e), D0.total) for e in path),
          "D0: fitted join has exactly the given marginals")
    check(sec, hF == bound == 2 * lg(3) - Fraction(4, 3), "D0: H(fitted join) = 2 log2 3 - 4/3 = bound")
    check(sec, hF != lg(len(J)), "D0: H(fitted join) != log2 |join|")
    print(f"  D0 on path 12,23: uniform join on {len(J)} points is infeasible; fitted join H = {hF}")

    # (c) raw source support vs join on the triangle
    sizes = {}
    for name, D in src.items():
        _, J, _ = completion(D, TRI)
        sizes[name] = len(J)
        check(sec, (lg(len(D.w)) == TRI_OUT[name][TOP3]) == (name == "L"),
              f"{name}: uniform on the raw support is the completion only for L")
    check(sec, sizes == {"L": 8, "R": 16}, "raw support 8 vs join sizes 8 (L), 16 (R)")
    print(f"  raw support |S| = 8 for both; |join| = {sizes['L']} (L), {sizes['R']} (R)")

    # (d) vertex marginals instead of pair marginals
    outs = {}
    for name, D in src.items():
        _, _, outs[name] = certify(sec, f"{name} vertices only", D, ((0,), (1,), (2,)),
                                   prof3(2, 2, 2, 4, 4, 4, 6))
    check(sec, outs["L"] is not None and outs["L"] == outs["R"],
          "vertex marginals only: L and R are not separated")
    tops = "/".join(str(o[TOP3]) if o else "?" for o in outs.values())

    # (e) x + y read as an integer sum instead of XOR
    Ri = push(R_int_map)
    Pi = profile(Ri)
    check(sec, Pi[(2,)] == Fraction(5, 2) and Pi != IN3, "integer x+y: H(B3) = 5/2, profiles differ")
    check(sec, not quasi_uniform(Ri), "integer x+y: not quasi-uniform")
    print(f"  vertex marginals only: tops {tops}; integer x+y: H(B3) = {Pi[(2,)]} instead of 2")


def n3_flag():
    sec = "n=3 nonuniform shared flag"
    ps = [Fraction(k, 12) for k in (0, 3, 4, 6, 8, 9, 12)]
    res = {}
    for p in ps:
        D = flagged(p)
        P = profile(D)
        h = hbin(p)
        check(sec, P == {T: h + IN3[T] for T in S3}, f"p={p}: input = h(p) + common profile")
        expect = {T: h + (1 - p) * TRI_OUT["L"][T] + p * TRI_OUT["R"][T] for T in S3}
        _, _, out = certify(sec, f"p={p}", D, TRI, expect, flag_of)
        if out:
            gap = out[TOP3] - P[TOP3]
            check(sec, gap == p, f"p={p}: completion gap = p bits")
            print(f"  p={str(p):<5} input top {P[TOP3]!s:<26} completion top {out[TOP3]!s:<26} gap {gap}")
        res[p] = (P, out)
    for p in ps:
        (Pp, Op), (Pq, Oq) = res[p], res[1 - p]
        check(sec, Pp == Pq, f"p={p} vs {1 - p}: identical input profiles")
        check(sec, (Op == Oq) == (p == 1 - p), f"p={p} vs {1 - p}: completions differ iff p != 1/2")
    Q, _, _ = completion(flagged(Fraction(1, 3)), TRI)
    check(sec, Q is None, "p=1/3: plain uniform join fails; the flag-blocked fit is required")


# ------------------------------------------------------------- n = 4 tests
def n4_cycle(src, tri):
    sec, neg = "n=4 cycle 12,23,34,14", "n=4 negative controls"
    print(head(4))
    outs = {}
    for name, D in src.items():
        D4 = relabel(D, DUP)
        P4 = profile(D4)
        check(sec, quasi_uniform(D4), f"{name}: quasi-uniform")
        check(sec, P4 == lift(IN3, DUP), f"{name}: input profile is the lifted n=3 profile")
        Q, _, out = certify(sec, f"{name} cycle", D4, CYCLE, lift(TRI_OUT[name], DUP))
        check(sec, Q is not None and tri[name] is not None and Q.same_law(relabel(tri[name], DUP)),
              f"{name}: completion is the lifted triangle completion")
        outs[name] = out
        print(row(f"{name} input", P4, 4))
        if out:
            print(row(f"{name} out cycle", out, 4))
    check(sec, bool(outs["L"] and outs["R"]) and (outs["L"][TOP4], outs["R"][TOP4]) == (3, 4),
          "tops 3 (L) and 4 (R)")
    cells = []
    for m in CYCLE:
        edges = tuple(e for e in CYCLE if e != m)
        t = {}
        for name, D in src.items():
            Q, _, _ = completion(relabel(D, DUP), edges)
            check(neg, Q is not None, f"cycle -{label(m)} {name}: certified")
            t[name] = entropy(Q.w, Q.total) if Q is not None else None
        want = 5 if m == (0, 3) else 4
        check(neg, t["L"] == t["R"] == want, f"cycle -{label(m)}: equal tops {want}")
        cells.append(f"-{label(m)}: {t['L']}/{t['R']}")
    print("  cycle missing one edge, tops L/R: " + ", ".join(cells))


def n4_tetra(src, tri, paths):
    sec, neg = "n=4 tetrahedral boundary, 2-share split", "n=4 negative controls"
    cols = ["full"] + ["-" + label(opposite(v)) for v in range(4)]
    print("  top completion entropy L/R; 'Ak->va,vb': s at va, Ak+s at vb, s uniform in F2^2")
    print("  -XYZ: facet XYZ missing; * = full boundary or missing facet opposite a share vertex")
    print(f"  {'split':<14}" + "".join(f"{c:>8}" for c in cols))
    counts, shown = Counter(), {}
    for k in range(3):
        for a, b in combinations(range(4), 2):
            sym = dict(zip([v for v in range(4) if v not in (a, b)],
                           [i for i in range(3) if i != k]))
            Ds = {name: split(D, k, a, b) for name, D in src.items()}
            ins = {name: profile(D4) for name, D4 in Ds.items()}
            tag = f"A{k + 1}->v{a + 1},v{b + 1}"
            check(sec, all(quasi_uniform(D4) for D4 in Ds.values()), f"{tag}: quasi-uniform")
            check(sec, ins["L"] == ins["R"] == split_profile(IN3, k, a, b), f"{tag}: input profiles")
            cells = []
            for miss in (None, 0, 1, 2, 3):
                edges = FACETS if miss is None else tuple(f for f in FACETS if f != opposite(miss))
                positive = miss is None or miss in (a, b)
                if positive:
                    base = {name: (TRI_OUT[name], tri[name]) for name in src}
                else:
                    d = next(v for v in sym if v != miss)
                    m = tuple(sorted((k, sym[d])))
                    base = {name: (path_out(name, m), paths.get((name, m))) for name in src}
                where = f"{tag} {cols[0 if miss is None else miss + 1]}"
                tops, joins = {}, {}
                for name, D4 in Ds.items():
                    bprof, blaw = base[name]
                    Q, J, out = certify(sec if positive else neg, f"{name} {where}", D4, edges,
                                        split_profile(bprof, k, a, b))
                    if Q is None:
                        continue
                    check(sec if positive else neg, blaw is not None and Q.same_law(split(blaw, k, a, b)),
                          f"{name} {where}: completion = split of the n=3 completion")
                    tops[name], joins[name] = out[TOP4], J
                    if (k, a, b, miss) == (0, 0, 3, None):
                        shown[name] = (ins[name], out)
                want = {"L": 5, "R": 6} if positive else {"L": 6, "R": 6}
                check(sec if positive else neg, tops == want, f"{where}: tops {want}")
                if positive and len(joins) == 2:
                    check(sec, set(joins["L"]) == set(Ds["L"].w) and len(joins["R"]) == 2 * len(Ds["R"].w),
                          f"{where}: raw support is the join for L, half of it for R")
                counts["separated" if tops.get("L") != tops.get("R") else "equal"] += 1
                cells.append(f"{tops.get('L')}/{tops.get('R')}{'*' if positive else ' '}")
            print(f"  {tag:<14}" + "".join(f"{c:>8}" for c in cells))
    check(sec, counts == Counter(separated=54, equal=36), "54 separated, 36 equal configurations")
    print(f"  configurations: {counts['separated']} separated, {counts['equal']} with equal tops")
    print("  full boundary, A1->v1,v4:")
    print(head(4))
    for name, (P4, out) in shown.items():
        print(row(f"{name} input", P4, 4))
        print(row(f"{name} out full boundary", out, 4))

    # wrong marginal order: pair marginals instead of facet marginals
    t_pairs, t_plain = {}, {}
    for name, D in src.items():
        Q, _, _ = completion(split(D, 0, 0, 3), tuple(combinations(range(4), 2)))
        check(neg, Q is not None, f"{name} pairs only: certified")
        t_pairs[name] = entropy(Q.w, Q.total) if Q is not None else None
        # no split: vertex 4 constant, facet 123 shows the whole source
        D4 = Dist({x + ((0, 0),): v for x, v in D.w.items()})
        Q, _, _ = completion(D4, FACETS)
        check(neg, Q is not None and Q.same_law(D4), f"{name} unsplit: completion is the source")
        t_plain[name] = entropy(Q.w, Q.total) if Q is not None else None
    check(neg, t_pairs["L"] == t_pairs["R"] == 7, "pair marginals only: equal tops 7")
    check(neg, t_plain["L"] == t_plain["R"] == 3, "no split: equal tops 3")
    print(f"  controls: pair marginals only -> {t_pairs['L']}/{t_pairs['R']}; "
          f"no split (v4 constant) -> {t_plain['L']}/{t_plain['R']}")


def report():
    print("== check counts ==")
    for sec, (passed, total) in TALLY.items():
        print(f"  {sec:<44} {passed:>4} / {total:<4}")
    passed = sum(p for p, _ in TALLY.values())
    total = sum(t for _, t in TALLY.values())
    print(f"  {'TOTAL':<44} {passed:>4} / {total:<4} failed: {total - passed}")
    for line in FAILED:
        print("  FAIL", line)
    return 1 if FAILED else 0


def main():
    print("== n=3: x, y, z fair independent bits; L = ((x,y),(y,z),(z,x)), R = ((z,x),(z,y),(z,x^y)) ==")
    print("   exact entropy profiles in bits; columns are sets of symbol positions")
    src = n3_sources()
    tri = n3_triangle(src)
    paths = n3_paths(src, tri)
    print("== n=3 negative controls ==")
    n3_negative(src)
    print("== n=3 nonuniform shared flag: F ~ Bernoulli(p) in every symbol, F=0 -> L, F=1 -> R ==")
    n3_flag()
    print("== n=4 cycle 12,23,34,14 with vertex 4 a copy of symbol 1 ==")
    n4_cycle(src, tri)
    print("== n=4 tetrahedral boundary, one symbol split into two additive shares ==")
    n4_tetra(src, tri, paths)
    return report()


if __name__ == "__main__":
    raise SystemExit(main())

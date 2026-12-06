"""Finite checks of the bull, substitution, local perfection and weighted budgets.

Graph checks use exhaustive subsets. Log bounds use directed integer rounding.
The checks are active in optimized mode.
"""

import sys
from fractions import Fraction
from itertools import combinations, permutations

RESULTS = []


def check(name, ok, detail=""):
    ok = bool(ok)
    RESULTS.append((name, ok))
    line = ("[PASS] " if ok else "[FAIL] ") + name
    if detail:
        line += " -- " + detail
    print(line)
    return ok


def info(text):
    print("       " + text)


def section(title):
    print()
    print("== " + title + " ==")


# ---------------------------------------------------------------------------
# Graphs: vertex set range(n), adjacency as a list of neighbour bitmasks.
# ---------------------------------------------------------------------------

def popcount(x):
    return x.bit_count()


def bits(mask):
    out = []
    v = 0
    while mask:
        if mask & 1:
            out.append(v)
        mask >>= 1
        v += 1
    return out


def to_mask(vertices):
    m = 0
    for v in vertices:
        m |= 1 << v
    return m


def all_pairs(n):
    return [(a, b) for a in range(n) for b in range(a + 1, n)]


def graph_from_edges(n, edges):
    adj = [0] * n
    for a, b in edges:
        if a == b or not (0 <= a < n and 0 <= b < n):
            raise ValueError("bad edge %r" % ((a, b),))
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj


def graph_from_code(n, code):
    """Labelled graph whose edge set is encoded by the bits of `code`."""
    pairs = all_pairs(n)
    return graph_from_edges(n, [pairs[i] for i in range(len(pairs)) if code >> i & 1])


def edges_of(adj):
    return [(a, b) for a, b in all_pairs(len(adj)) if adj[a] >> b & 1]


def complement(adj):
    n = len(adj)
    full = (1 << n) - 1
    return [full & ~adj[v] & ~(1 << v) for v in range(n)]


def induced(adj, vertices):
    vertices = list(vertices)
    index = {v: i for i, v in enumerate(vertices)}
    new = [0] * len(vertices)
    for v in vertices:
        for u in vertices:
            if u != v and adj[v] >> u & 1:
                new[index[v]] |= 1 << index[u]
    return new


def disjoint_union(g, h):
    shift = len(g)
    return list(g) + [m << shift for m in h]


def add_universal_vertex(adj):
    n = len(adj)
    return [m | (1 << n) for m in adj] + [(1 << n) - 1]


def cycle(n):
    return graph_from_edges(n, [(i, (i + 1) % n) for i in range(n)])


def path(n):
    return graph_from_edges(n, [(i, i + 1) for i in range(n - 1)])


def complete(n):
    return graph_from_edges(n, all_pairs(n))


def edgeless(n):
    return [0] * n


K1 = [0]
BULL = graph_from_edges(5, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4)])
PAW = graph_from_edges(4, [(0, 1), (0, 2), (1, 2), (0, 3)])
P4 = path(4)


def is_isomorphism(g, h, p):
    n = len(g)
    for a in range(n):
        for b in range(a + 1, n):
            if (g[a] >> b & 1) != (h[p[a]] >> p[b] & 1):
                return False
    return True


def isomorphisms(g, h):
    if len(g) != len(h):
        return []
    return [p for p in permutations(range(len(g))) if is_isomorphism(g, h, p)]


def is_module(adj, s):
    """Every vertex outside s sees all of s or none of s."""
    for v in range(len(adj)):
        if s >> v & 1:
            continue
        seen = adj[v] & s
        if seen != 0 and seen != s:
            return False
    return True


def nontrivial_modules(adj):
    n = len(adj)
    return [s for s in range(1 << n) if 2 <= popcount(s) < n and is_module(adj, s)]


BULL_DEGREES = [1, 1, 2, 3, 3]


def is_bull_on(adj, vertices):
    """Degree-sequence test for an induced bull on 5 vertices.

    The claim that the bull is the only 5-vertex graph with degree sequence
    (1,1,2,3,3) is checked against an explicit isomorphism test in section A.
    """
    s = to_mask(vertices)
    return sorted(popcount(adj[v] & s) for v in vertices) == BULL_DEGREES


def find_induced_bull(adj):
    for vs in combinations(range(len(adj)), 5):
        if is_bull_on(adj, vs):
            return vs
    return None


def compose(quotient, modules):
    """Replace quotient vertex i by the graph modules[i] (substitution)."""
    owner = []
    offsets = []
    for i, h in enumerate(modules):
        offsets.append(len(owner))
        owner.extend((i, a) for a in range(len(h)))
    n = len(owner)
    adj = [0] * n
    for x in range(n):
        i, a = owner[x]
        for y in range(n):
            if x == y:
                continue
            j, b = owner[y]
            if i == j:
                edge = modules[i][a] >> b & 1
            else:
                edge = quotient[i] >> j & 1
            if edge:
                adj[x] |= 1 << y
    return adj, offsets


def subset_tables(adj, weight):
    """For every vertex subset: is it a clique, is it stable, and its weight."""
    n = len(adj)
    size = 1 << n
    clique = [False] * size
    stable = [False] * size
    wsum = [0] * size
    clique[0] = stable[0] = True
    for m in range(1, size):
        low = m & -m
        v = low.bit_length() - 1
        rest = m ^ low
        wsum[m] = wsum[rest] + weight[v]
        clique[m] = clique[rest] and (rest & ~adj[v]) == 0
        stable[m] = stable[rest] and (rest & adj[v]) == 0
    return clique, stable, wsum


def maximal_members(n, table, members):
    out = []
    for m in members:
        if all((m >> v & 1) or not table[m | (1 << v)] for v in range(n)):
            out.append(m)
    return out


# ---------------------------------------------------------------------------
# A. Bull: self-complementary and prime
# ---------------------------------------------------------------------------

def bull_structure():
    section("A. The bull is self-complementary and prime")
    pairs5 = all_pairs(5)

    def code5(adj):
        return sum(1 << i for i, (a, b) in enumerate(pairs5) if adj[a] >> b & 1)

    labelled_bulls = set()
    for p in permutations(range(5)):
        image = graph_from_edges(5, [(p[a], p[b]) for a, b in edges_of(BULL)])
        labelled_bulls.add(code5(image))

    detector_agrees = True
    complement_agrees = True
    for code in range(1 << 10):
        g = graph_from_code(5, code)
        if is_bull_on(g, range(5)) != (code in labelled_bulls):
            detector_agrees = False
        if (find_induced_bull(g) is None) != (find_induced_bull(complement(g)) is None):
            complement_agrees = False
    check("degree-sequence bull test agrees with the isomorphism test on all 1024 labelled 5-vertex graphs",
          detector_agrees)
    check("there are 120/|Aut(bull)| = 60 labelled bulls", len(labelled_bulls) == 60,
          "%d found" % len(labelled_bulls))

    anti = isomorphisms(BULL, complement(BULL))
    check("bull is isomorphic to its complement", len(anti) > 0,
          "map %s; %d such maps" % (anti[0] if anti else None, len(anti)))
    mods = nontrivial_modules(BULL)
    check("bull has no module S with 2 <= |S| <= 4 (prime)", not mods,
          "%d nontrivial modules" % len(mods))
    check("a 5-vertex graph is bull-free iff its complement is (all 1024)", complement_agrees)

    check("control: P4 is self-complementary and prime",
          isomorphisms(P4, complement(P4)) and not nontrivial_modules(P4))
    check("negative control: the paw is not self-complementary",
          not isomorphisms(PAW, complement(PAW)))
    paw_mods = nontrivial_modules(PAW)
    check("negative control: the module detector finds a module in the paw", paw_mods,
          "modules %s" % [bits(m) for m in paw_mods])


# ---------------------------------------------------------------------------
# B. Substitution preserves bull-freeness
# ---------------------------------------------------------------------------

def substitution_examples():
    section("B. Substitution of bull-free graphs (exhaustive small labelled cases)")
    two_three = [graph_from_code(2, c) for c in range(2)] + [graph_from_code(3, c) for c in range(8)]
    g4 = [graph_from_code(4, c) for c in range(64)]
    g5_free = [g for g in (graph_from_code(5, c) for c in range(1024)) if find_induced_bull(g) is None]
    check("bull-free labelled 5-vertex graphs number 1024 - 60 = 964", len(g5_free) == 964,
          "%d found" % len(g5_free))

    # Every labelled graph is listed, so substituting at vertex 0 covers every
    # (graph, vertex) pair up to relabelling.
    jobs = []
    for g in g4:
        for h in two_three:
            jobs.append((g, h))
    for g in g5_free:
        for h in two_three[:2]:
            jobs.append((g, h))
    for h in g5_free:
        for g in (complete(2), edgeless(2)):
            jobs.append((g, h))
    with_bull = 0
    for g, h in jobs:
        composite = compose(g, [h] + [K1] * (len(g) - 1))[0]
        if find_induced_bull(composite) is not None:
            with_bull += 1
    check("every composite G[0 <- H] of bull-free G and H is bull-free", with_bull == 0,
          "%d composites, %d contain a bull" % (len(jobs), with_bull))

    check("negative control: bull[0 <- K2] contains a bull (G not bull-free)",
          find_induced_bull(compose(BULL, [complete(2)] + [K1] * 4)[0]) is not None)
    check("negative control: K2[0 <- bull] contains a bull (H not bull-free)",
          find_induced_bull(compose(complete(2), [BULL, K1])[0]) is not None)

    # Drop the module condition. Copy 0 keeps N_G(0); copy 1 gets an arbitrary
    # outside neighbourhood T. Only T = N_G(0) is a genuine substitution.
    genuine_bad = 0
    module_flag_mismatch = 0
    broken_total = 0
    broken_with_bull = 0
    example = None
    for g in g4:
        n0 = g[0] & 0b1110
        for h in two_three[:2]:
            base = compose(g, [h, K1, K1, K1])[0]  # G-vertex u >= 1 becomes u + 1
            for t in range(0, 16, 2):
                adj = list(base)
                for u in (1, 2, 3):
                    x = u + 1
                    if t >> u & 1:
                        adj[1] |= 1 << x
                        adj[x] |= 1 << 1
                    else:
                        adj[1] &= ~(1 << x)
                        adj[x] &= ~(1 << 1)
                genuine = (t == n0)
                if is_module(adj, 0b11) != genuine:
                    module_flag_mismatch += 1
                found = find_induced_bull(adj)
                if genuine:
                    if found is not None:
                        genuine_bad += 1
                else:
                    broken_total += 1
                    if found is not None:
                        broken_with_bull += 1
                        if example is None:
                            example = (edges_of(g), "K2" if h[0] else "2K1", bits(t), found)
    check("genuine substitutions in the perturbation family are bull-free", genuine_bad == 0)
    check("the pair {0,1} is a module exactly when T = N_G(0)", module_flag_mismatch == 0)
    check("negative control: some non-module 'substitution' creates a bull", broken_with_bull > 0,
          "%d of %d contain a bull; e.g. G edges %s, H=%s, T=%s, bull on %s"
          % ((broken_with_bull, broken_total) + (example if example else (None,) * 4)))


# ---------------------------------------------------------------------------
# C. Weighted clique / independence numbers vs. quotient budgets
# ---------------------------------------------------------------------------

def weighted_numbers(adj, weight):
    clique, stable, wsum = subset_tables(adj, weight)
    omega = max(wsum[m] for m in range(len(wsum)) if clique[m])
    alpha = max(wsum[m] for m in range(len(wsum)) if stable[m])
    return omega, alpha


def quotient_max(quotient, budget, over_cliques):
    clique, stable, wsum = subset_tables(quotient, budget)
    table = clique if over_cliques else stable
    return max(wsum[m] for m in range(len(wsum)) if table[m])


def module_examples():
    f = Fraction
    c5w = [1, 2, 3, 4, 5]
    return [
        ("E1 bull[K2, C5, P3, 2K1, K1]", BULL,
         [(complete(2), [2, 3]), (cycle(5), c5w), (path(3), [4, 1, 4]),
          (edgeless(2), [3, 3]), (K1, [7])]),
        ("E2 C5[K3, K1, C5, 2K1, P3] rational weights", cycle(5),
         [(complete(3), [f(1, 2), f(1, 3), f(1, 6)]), (K1, [f(5, 4)]),
          (cycle(5), [f(k, 7) for k in c5w]), (edgeless(2), [f(2, 3), f(2, 3)]),
          (path(3), [f(1, 2), f(3, 2), f(1, 2)])]),
        ("E3 K2[C5, K1]", complete(2), [(cycle(5), c5w), (K1, [1])]),
    ]


def module_budgets():
    section("C. Weighted omega/alpha: exhaustive subsets vs quotient budgets")
    swapped_detected = False
    dropped_detected = False
    for name, quotient, mods in module_examples():
        graphs = [h for h, _ in mods]
        weights = [w for _, ws in mods for w in ws]
        g, offsets = compose(quotient, graphs)
        signatures = set((len(h), tuple(edges_of(h)), tuple(ws)) for h, ws in mods)
        check(name + ": at least two pairwise unequal modules",
              len(mods) >= 2 and len(signatures) == len(mods),
              "module sizes %s" % [len(h) for h in graphs])
        check(name + ": each module vertex set is a module of the composite",
              all(is_module(g, to_mask(range(off, off + len(h)))) for off, h in zip(offsets, graphs)))
        omega, alpha = weighted_numbers(g, weights)
        c_budget, a_budget, total = [], [], []
        for h, ws in mods:
            o, a = weighted_numbers(h, ws)
            c_budget.append(o)
            a_budget.append(a)
            total.append(sum(ws, 0))
        q_omega = quotient_max(quotient, c_budget, True)
        q_alpha = quotient_max(quotient, a_budget, False)
        info("%s: n=%d, exhaustive omega_w=%s alpha_w=%s; budgets omega=%s alpha=%s"
             % (name, len(g), omega, alpha, [str(c) for c in c_budget], [str(a) for a in a_budget]))
        info("bull-free composite: %s" % (find_induced_bull(g) is None))
        check(name + ": omega_w(G) = max over quotient cliques of sum omega_w(H_i)", omega == q_omega,
              "%s vs %s" % (omega, q_omega))
        check(name + ": alpha_w(G) = max over quotient stable sets of sum alpha_w(H_i)", alpha == q_alpha,
              "%s vs %s" % (alpha, q_alpha))
        if quotient_max(quotient, a_budget, True) != omega or quotient_max(quotient, c_budget, False) != alpha:
            swapped_detected = True
        if quotient_max(quotient, total, True) != omega or quotient_max(quotient, total, False) != alpha:
            dropped_detected = True
    check("negative control: swapped budgets (alpha for cliques, omega for stable sets) disagree somewhere",
          swapped_detected)
    check("negative control: dropped budgets (total module weight) disagree somewhere", dropped_detected)


# ---------------------------------------------------------------------------
# D. Perfect neighbourhood or antineighbourhood
# ---------------------------------------------------------------------------

def is_perfect(adj):
    """Definition check: chi = omega on every induced subgraph (exact DP)."""
    n = len(adj)
    size = 1 << n
    _, stable, _ = subset_tables(adj, [0] * n)
    omega = [0] * size
    chi = [0] * size
    for m in range(1, size):
        low = m & -m
        v = low.bit_length() - 1
        rest = m ^ low
        omega[m] = max(omega[rest], 1 + omega[rest & adj[v]])
        best = n + 1
        sub = rest
        while True:
            colour_class = sub | low
            if stable[colour_class]:
                candidate = 1 + chi[m ^ colour_class]
                if candidate < best:
                    best = candidate
            if sub == 0:
                break
            sub = (sub - 1) & rest
        chi[m] = best
        if chi[m] != omega[m]:
            return False
    return True


def neighbourhoods(adj, v):
    nb = bits(adj[v])
    anti = [u for u in range(len(adj)) if u != v and not adj[v] >> u & 1]
    return nb, anti


def hypothesis_failures(adj):
    fails = []
    for v in range(len(adj)):
        nb, anti = neighbourhoods(adj, v)
        if not (is_perfect(induced(adj, nb)) or is_perfect(induced(adj, anti))):
            fails.append(v)
    return fails


def local_perfection():
    section("D. Hypothesis: each vertex has a perfect neighbourhood or antineighbourhood")
    c5 = cycle(5)
    check("C5 is bull-free", find_induced_bull(c5) is None)
    check("C5 itself is not perfect (so the positive example is not trivial)", not is_perfect(c5))
    hereditary_ok = all(not hypothesis_failures(induced(c5, bits(m))) for m in range(1, 32))
    check("positive: every induced subgraph of C5 satisfies the hypothesis at every vertex", hereditary_ok)
    perfect_nbhds = all(is_perfect(induced(c5, neighbourhoods(c5, v)[0])) for v in range(5))
    check("positive: every vertex of C5 has a perfect neighbourhood (2K1)", perfect_nbhds)

    w5 = add_universal_vertex(c5)
    neg = disjoint_union(w5, cycle(5))
    hub = 5
    check("negative graph W5 + C5 (11 vertices) is bull-free", find_induced_bull(neg) is None)
    nb, anti = neighbourhoods(neg, hub)
    check("negative: the hub's neighbourhood induces C5 and is not perfect",
          isomorphisms(induced(neg, nb), c5) and not is_perfect(induced(neg, nb)))
    check("negative: the hub's antineighbourhood induces C5 and is not perfect",
          isomorphisms(induced(neg, anti), c5) and not is_perfect(induced(neg, anti)))
    fails = hypothesis_failures(neg)
    check("negative: the hypothesis fails exactly at the hub", fails == [hub], "failing vertices %s" % fails)
    check("control: W5 alone satisfies it (hub antineighbourhood is empty)", not hypothesis_failures(w5))


# ---------------------------------------------------------------------------
# E. Weighted inequality with rigorous logarithm enclosures
# ---------------------------------------------------------------------------

PREC = 100
SCALE = 1 << PREC
TERMS = 26
B_PREC = 96
B_SCALE = 1 << B_PREC
ONE_PRODUCT = B_SCALE * B_SCALE
LOG_DIVISOR = 708


def ceil_div(a, b):
    return -((-a) // b)


def atanh_log_enclosure(r):
    """Integers (lo, hi) with lo/2^PREC <= ln(r) <= hi/2^PREC, 1 <= r <= 2.

    ln r = 2 sum_k u^(2k+1)/(2k+1) with u = (r-1)/(r+1) in [0, 1/3]. Every
    rounding is directed. The tail after TERMS terms is at most
    2 u^(2N+1) / ((2N+1)(1-u^2)) <= 9 u^(2N+1) / (4(2N+1)).
    """
    r = Fraction(r)
    if r < 1 or r > 2:
        raise ValueError("argument out of range")
    if r == 1:
        return 0, 0
    u = (r - 1) / (r + 1)
    p, q = u.numerator, u.denominator
    p2, q2 = p * p, q * q
    pw_lo = (p * SCALE) // q
    pw_hi = ceil_div(p * SCALE, q)
    s_lo = 0
    s_hi = 0
    for k in range(TERMS):
        d = 2 * k + 1
        s_lo += (2 * pw_lo) // d
        s_hi += ceil_div(2 * pw_hi, d)
        pw_lo = (pw_lo * p2) // q2
        pw_hi = ceil_div(pw_hi * p2, q2)
    tail = ceil_div(9 * pw_hi, 4 * (2 * TERMS + 1))
    return s_lo, s_hi + tail


LN2_LO, LN2_HI = atanh_log_enclosure(2)


def ln_enclosure(t):
    """Fractions (lo, hi) with lo <= ln(t) <= hi, for rational t >= 1."""
    t = Fraction(t)
    if t < 1:
        raise ValueError("ln_enclosure needs t >= 1")
    m = (t.numerator // t.denominator).bit_length() - 1
    r = t / (1 << m)
    lo, hi = atanh_log_enclosure(r)
    return Fraction(m * LN2_LO + lo, SCALE), Fraction(m * LN2_HI + hi, SCALE)


_B_CACHE = {}


def b_enclosure(z):
    """Integers (lo, hi) with lo/2^B_PREC <= B(z) <= hi/2^B_PREC; B(0) = 0."""
    z = Fraction(z)
    cached = _B_CACHE.get(z)
    if cached is not None:
        return cached
    if z < 0:
        raise ValueError("negative weight")
    if z == 0:
        result = (0, 0)
    else:
        z2 = z * z
        if z <= 1:
            lo, hi = ln_enclosure(1 / z)
            f_lo = z2 * (1 + lo / LOG_DIVISOR)
            f_hi = z2 * (1 + hi / LOG_DIVISOR)
        else:
            lo, hi = ln_enclosure(z)
            f_lo = z2 * (1 - hi / LOG_DIVISOR)
            f_hi = z2 * (1 - lo / LOG_DIVISOR)
        result = ((f_lo.numerator * B_SCALE) // f_lo.denominator,
                  ceil_div(f_hi.numerator * B_SCALE, f_hi.denominator))
        if result[0] < 0:
            raise ValueError("negative lower enclosure")
    _B_CACHE[z] = result
    return result


def evaluate(x, y):
    """Enclosure of sum B(x_i)B(y_i), scaled by B_SCALE^2, and the exact x.y."""
    lo = 0
    hi = 0
    dot = Fraction(0)
    for a, b in zip(x, y):
        a_lo, a_hi = b_enclosure(a)
        b_lo, b_hi = b_enclosure(b)
        lo += a_lo * b_lo
        hi += a_hi * b_hi
        dot += a * b
    return lo, hi, dot


def marginals(n, weighted_sets):
    total = sum((Fraction(w) for _, w in weighted_sets), Fraction(0))
    z = [Fraction(0)] * n
    for s, w in weighted_sets:
        share = Fraction(w) / total
        for v in bits(s):
            z[v] += share
    return z


def within_budget(z, family):
    return all(sum((z[v] for v in bits(m)), Fraction(0)) <= 1 for m in family)


def indicator(n, mask, scale=1):
    return [Fraction(scale) if mask >> v & 1 else Fraction(0) for v in range(n)]


class Lcg:
    def __init__(self, seed):
        self.state = seed

    def next(self, bound):
        self.state = (1103515245 * self.state + 12345) % (1 << 31)
        return (self.state >> 16) % bound


def set_families(adj):
    n = len(adj)
    clique, stable, _ = subset_tables(adj, [0] * n)
    cliques = [m for m in range(1, 1 << n) if clique[m]]
    stables = [m for m in range(1, 1 << n) if stable[m]]
    return cliques, stables, maximal_members(n, clique, cliques), maximal_members(n, stable, stables)


def distributions(adj, rng):
    n = len(adj)
    cliques, stables, max_cliques, max_stables = set_families(adj)
    big_k = max(cliques, key=lambda m: (popcount(m), -m))
    big_s = max(stables, key=lambda m: (popcount(m), -m))

    def random_weights(family):
        ws = [(m, rng.next(6)) for m in family]
        if all(w == 0 for _, w in ws):
            ws[0] = (ws[0][0], 1)
        return ws

    eps_x = Fraction(1, 10 ** 6)
    eps_y = Fraction(1, 10 ** 9)
    dists = [
        ("uniform over maximal sets",
         marginals(n, [(m, 1) for m in max_cliques]), marginals(n, [(m, 1) for m in max_stables])),
        ("single maximum sets",
         marginals(n, [(big_k, 1)]), marginals(n, [(big_s, 1)])),
        ("pseudo-random over all sets",
         marginals(n, random_weights(cliques)), marginals(n, random_weights(stables))),
        ("tiny masses",
         marginals(n, [(big_k, 1 - eps_x), (1 << (n - 1), eps_x)]),
         marginals(n, [(big_s, 1 - eps_y), (1, eps_y)])),
    ]
    return dists, max_cliques, max_stables


def weighted_examples():
    section("E. sum B(x_i)B(y_i) <= 1 with B(z) = z^2 (1 + ln(1/z)/708)")

    lo, hi = ln_enclosure(1)
    check("ln(1) enclosure is exactly [0, 0]", lo == 0 and hi == 0)
    widest = Fraction(0)
    for t in (Fraction(2), Fraction(3), Fraction(7, 5), Fraction(10), Fraction(10**6), Fraction(10**9, 3)):
        lo, hi = ln_enclosure(t)
        check("log bounds ordered at %s" % t, 0 <= lo <= hi)
        widest = max(widest, hi - lo)
    check("all log enclosures are narrower than 2^-70", widest < Fraction(1, 2**70))
    l2, l3, l6 = ln_enclosure(2), ln_enclosure(3), ln_enclosure(6)
    check("ln(6) enclosure meets ln(2) + ln(3) enclosure",
          l6[0] <= l2[1] + l3[1] and l2[0] + l3[0] <= l6[1])

    graphs = []
    for n in range(1, 5):
        for code in range(1 << (n * (n - 1) // 2)):
            graphs.append(("n=%d code=%d" % (n, code), graph_from_code(n, code)))
    for code in range(0, 1024, 9):
        graphs.append(("n=5 code=%d" % code, graph_from_code(5, code)))
    c5 = cycle(5)
    named = [
        ("C5", c5), ("W5", add_universal_vertex(c5)), ("C5+K1", disjoint_union(c5, K1)),
        ("P5", path(5)), ("house", complement(path(5))), ("C6", cycle(6)),
        ("complement C6", complement(cycle(6))),
        ("W5+C5", disjoint_union(add_universal_vertex(c5), c5)),
    ]
    for name, quotient, mods in module_examples()[1:]:
        named.append((name, compose(quotient, [h for h, _ in mods])[0]))
    for name, g in named:
        check("test graph %s is bull-free" % name, find_induced_bull(g) is None)
    graphs.extend(named)

    rng = Lcg(20260101)
    cases = distinct = with_zero = equality = outside_dual = 0
    used_graphs = 0
    upper_ok = dot_ok = order_ok = budget_ok = True
    worst = Fraction(0)
    for name, g in graphs:
        if find_induced_bull(g) is not None:
            continue
        used_graphs += 1
        dists, max_cliques, max_stables = distributions(g, rng)
        # Direct normalization can give weights outside the hulls of set indicators.
        numerators = [1 + (v % 3) for v in range(len(g))]
        alpha, omega = (max(sum(nums[v] for v in bits(m)) for m in family)
                        for nums, family in ((numerators, max_stables), (numerators, max_cliques)))
        dists.append(("direct budgets", [Fraction(v, alpha) for v in numerators],
                      [Fraction(v, omega) for v in numerators]))
        if name == "C5":
            dists.append(("all halves", [Fraction(1, 2)] * 5, [Fraction(1, 2)] * 5))
        for label, x, y in dists:
            cases += 1
            if not (within_budget(x, max_stables) and within_budget(y, max_cliques)):
                budget_ok = False
            if x != y:
                distinct += 1
            if any(v == 0 for v in x) or any(v == 0 for v in y):
                with_zero += 1
            lo, hi, dot = evaluate(x, y)
            if lo > hi:
                order_ok = False
            if dot > 1:
                if label in ("direct budgets", "all halves"):
                    outside_dual += 1
                else:
                    dot_ok = False
            if hi > ONE_PRODUCT:
                upper_ok = False
                print("       violation candidate: %s / %s" % (name, label))
            if hi == ONE_PRODUCT:
                equality += 1
            worst = max(worst, Fraction(hi, ONE_PRODUCT))
    info("%d bull-free graphs, %d (x, y) cases, %d with x != y, %d with exact zeros"
         % (used_graphs, cases, distinct, with_zero))
    check("x is a stable-set-budget feasible and y is clique-budget feasible",
          budget_ok)
    check("cases include x != y and exact zero coordinates", distinct > 0 and with_zero > 0)
    check("incidence-marginal pairs have dot product at most one", dot_ok)
    check("directly normalized feasible pairs can have dot product above one", outside_dual > 0,
          "%d such pairs" % outside_dual)
    check("lower enclosure <= upper enclosure in every case", order_ok)
    check("rigorous upper bound of sum B(x_i)B(y_i) is <= 1 in every case", upper_ok,
          "max upper bound %s; %d cases reach exactly 1 (x = 1_K, y = 1_S, |K & S| = 1)"
          % (worst, equality))

    # Negative controls: lower enclosures must exceed 1, and the budget
    # verifier must reject the inputs.
    reversed_ok = scaled_ok = dropped_ok = True
    for name, g in (("P3", path(3)), ("C5", cycle(5)), ("house", complement(path(5)))):
        n = len(g)
        cliques, stables, max_cliques, max_stables = set_families(g)
        big_k = max(cliques, key=lambda m: (popcount(m), -m))
        big_s = max(stables, key=lambda m: (popcount(m), -m))
        meet = [m for m in max_stables if m & big_k][0]

        x = indicator(n, big_k)
        lo, _, _ = evaluate(x, x)
        if not (lo > ONE_PRODUCT and not within_budget(x, max_cliques)):
            reversed_ok = False

        x2 = indicator(n, big_k, 2)
        y = indicator(n, meet)
        lo, _, _ = evaluate(x2, y)
        if not (lo > ONE_PRODUCT and not within_budget(x2, max_stables)):
            scaled_ok = False

        xs = indicator(n, big_s)
        lo, _, _ = evaluate(xs, xs)
        if not (lo > ONE_PRODUCT and not within_budget(xs, max_stables)):
            dropped_ok = False
    check("negative control (reversed: y also a clique distribution) exceeds 1 and is rejected", reversed_ok)
    check("negative control (normalisation dropped: x = 2*1_K) exceeds 1 and is rejected", scaled_ok)
    check("negative control (clique constraint dropped: x = y = 1_S) exceeds 1 and is rejected", dropped_ok)


def main():
    bull_structure()
    substitution_examples()
    module_budgets()
    local_perfection()
    weighted_examples()
    passed = sum(1 for _, ok in RESULTS if ok)
    print()
    print("summary: %d/%d checks passed" % (passed, len(RESULTS)))
    print("scope: finite explicit instances only; these checks do not prove the general theorems.")
    return 0 if passed == len(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())

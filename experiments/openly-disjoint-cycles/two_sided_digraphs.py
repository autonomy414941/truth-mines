"""The two-sided regular digraphs D(b, l) and a small separator for each of their vertices.

Parameters: integers b >= 1 and l >= max(2, 3b - 1) such that 2b divides l(l+1) + b(b-1).
Derived numbers:

    r = (l(l+1) + b(b-1)) / (2b)     the degree
    k = r - l                        heads per side
    p = ceil(l / (2b))               blocks per stage
    G = 2bp                          joints per stage

Vertices. There are two stages c in {0, 1}. Each stage has 2p sides q in {0, ..., 2p-1};
sides q and q ^ 1 are partners and form a block. Side (c, q) has

    heads   ("K", c, q, h)   for h in {0, ..., k-1},
    a chain ("L", c, q, i)   for i in {1, ..., l},
    joints  ("O", c, q, g)   for g in {0, ..., b-1}.

Arcs. Write q' for the partner side of q.

    A1  chain i -> chain j of the same side, for i < j <= l - max(0, b - i)
    A2  chain i -> heads (X_i + e) mod k of the same side, for 0 <= e < i - b,
        where X_i = (i-b-1)(i-b)/2
    A3  chain i -> every head of the partner side
    A4  chain i -> every joint of the same side
    A5  head h  -> every chain vertex of the same side
    A6  head h  -> heads (h + e) mod k of the partner side, for 1 <= e <= k - b
    A7  head h  -> every joint of the same side
    A8  the joint with index (b*q + n) mod G of stage 1 - c -> chain i of side (c, q),
        for D_i <= n < D_i + d_i

In A8 the joint ("O", c, q, g) has index b*q + g, the number d_i is the number of arcs that
chain vertex i still needs after A1 and A5,

    d_i = l - i + 1 + max(0, min(b - 1, i - (l - b) - 1)),

and D_i = d_1 + ... + d_{i-1}.
"""
from collections import namedtuple

Parameters = namedtuple("Parameters", "b l r k p joints_per_stage vertices bound")


def parameters(b, l):
    """The derived numbers of D(b, l); raises ValueError when (b, l) is not admissible."""
    if b < 1 or l < max(2, 3 * b - 1):
        raise ValueError(f"need b >= 1 and l >= max(2, 3b - 1), got b={b}, l={l}")
    twice_b_r = l * (l + 1) + b * (b - 1)
    if twice_b_r % (2 * b):
        raise ValueError(f"2b does not divide l(l+1) + b(b-1) for b={b}, l={l}")
    r = twice_b_r // (2 * b)
    k = r - l
    p = -(-l // (2 * b))
    joints = 2 * b * p
    return Parameters(b, l, r, k, p, joints, 4 * p * (r + b), max(k + 2 * b, joints))


def admissible(max_degree):
    """All admissible (b, l) with degree at most max_degree, sorted by degree."""
    found = []
    for b in range(1, max_degree + 1):
        l = max(2, 3 * b - 1)
        while l * (l + 1) + b * (b - 1) <= 2 * b * max_degree:
            if (l * (l + 1) + b * (b - 1)) % (2 * b) == 0:
                found.append((b, l))
            l += 1
    return sorted(found, key=lambda t: (parameters(*t).r, t))


def needed(par, i):
    """d_i: the number of arcs from joints that chain vertex i receives."""
    return par.l - i + 1 + max(0, min(par.b - 1, i - (par.l - par.b) - 1))


def offset(par, i):
    """D_i = d_1 + ... + d_{i-1}."""
    return sum(needed(par, j) for j in range(1, i))


def chain_heads(par, i):
    """The heads of its own side that chain vertex i points to (rule A2)."""
    start = (i - par.b - 1) * (i - par.b) // 2
    return [(start + e) % par.k for e in range(i - par.b)]


def vertices(par):
    """All vertices in a fixed order: by stage, side, then heads, chain, joints."""
    order = []
    for c in (0, 1):
        for q in range(2 * par.p):
            order.extend(("K", c, q, h) for h in range(par.k))
            order.extend(("L", c, q, i) for i in range(1, par.l + 1))
            order.extend(("O", c, q, g) for g in range(par.b))
    return order


def arcs(par):
    """The list of arcs, one entry per application of a rule A1 to A8."""
    b, l, k = par.b, par.l, par.k
    total = par.joints_per_stage
    result = []
    for c in (0, 1):
        for q in range(2 * par.p):
            partner = q ^ 1
            for i in range(1, l + 1):
                u = ("L", c, q, i)
                result.extend((u, ("L", c, q, j)) for j in range(i + 1, l - max(0, b - i) + 1))
                result.extend((u, ("K", c, q, h)) for h in chain_heads(par, i))
                result.extend((u, ("K", c, partner, h)) for h in range(k))
                result.extend((u, ("O", c, q, g)) for g in range(b))
                for n in range(offset(par, i), offset(par, i) + needed(par, i)):
                    index = (b * q + n) % total
                    result.append((("O", 1 - c, index // b, index % b), u))
            for h in range(k):
                u = ("K", c, q, h)
                result.extend((u, ("L", c, q, i)) for i in range(1, l + 1))
                result.extend((u, ("K", c, partner, (h + e) % k)) for e in range(1, k - b + 1))
                result.extend((u, ("O", c, q, g)) for g in range(b))
    return result


def digraph(par):
    """D(b, l) as a dict: vertex -> set of out-neighbours."""
    out = {v: set() for v in vertices(par)}
    for u, w in arcs(par):
        out[u].add(w)
    return out


def separator(par, v):
    """A set of other vertices that meets every cycle through v; at most par.bound vertices."""
    kind, c, q, x = v
    if kind == "L":
        return ({("K", c, q, h) for h in range(par.k)}
                | {("O", c, side, g) for side in (q, q ^ 1) for g in range(par.b)})
    if kind == "K":
        return ({("L", c, q, i) for i in range(1, par.l + 1) if x in chain_heads(par, i)}
                | {("K", c, q ^ 1, h) for h in range(par.k)}
                | {("O", c, q, g) for g in range(par.b)})
    return {("O", 1 - c, side, g) for side in range(2 * par.p) for g in range(par.b)}

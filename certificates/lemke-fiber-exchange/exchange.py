"""Exact evaluation of a pebbling certificate leaf."""
from functools import cache

from factor import COST, bid_table, factor, native_price, require


def lines(root):
    a, b = divmod(root, 8)
    for i in range(8):
        yield a, b, i, tuple(8 * i + j for j in range(8))
    for j in range(8):
        yield b, a, j, tuple(8 * i + j for i in range(8))


def initial(root, u, v):
    a, b = divmod(root, 8)
    hi = [min((u[i] + 1) * COST[b][j], (v[j] + 1) * COST[a][i],
              COST[a][i] * COST[b][j]) - 1 for i in range(8) for j in range(8)]
    return [0] * 64, hi


@cache
def domain(c, h, p, ml, mh, el, eh, target, total_lo, total_hi):
    tab = bid_table(c, p)
    # An actual fiber cannot meet demand h+1 from its own stock.
    return tuple((m, e) for e in range(el, eh + 1)
                 for m in range(max(ml, total_lo - e), min(mh, target - e, total_hi - e) + 1)
                 if tab[m][h + 1] > e)


def local(c, h, sites, p, lo, hi, target, tl, th):
    z = sites[p]
    return domain(c, h, p, sum(lo[j] for j in sites) - lo[z], sum(hi[j] for j in sites) - hi[z],
                  lo[z], hi[z], target, tl, th)


def charge(d, n):
    return d * n if n >= 0 else -((-n) // d)


def evaluation(root, u, v, target, bank, leaf, lo, hi, tlo, thi):
    scale, weights, exchanges, prices = leaf
    require(type(scale) is int and scale > 0 and len(exchanges) == 2 and len(prices) == 16,
            "leaf dimensions")
    coverage = [0] * 64
    bound = 0
    for j, k in weights:
        require(type(k) is int and k > 0 and 0 <= j < len(bank), "fringe multiplier")
        w = bank[j]
        for i, z in enumerate(w):
            coverage[i] += k * z
        bound += k * sum(w)
    for dr, trade in enumerate(exchanges):
        a = (root // 8, root % 8)[dr]
        for hub, b, k in trade:
            require(0 <= hub < 8 and 0 <= b < len(factor(a)[1]) and type(k) is int and k > 0,
                    "exchange multiplier")
            bound -= k
    for line, (a, c, i, sites) in enumerate(lines(root)):
        h = (u + v)[line]
        native, portals = prices[line]
        dr = line // 8
        port = COST[c].index(max(COST[c]))
        payments = {}
        for hub, b, k in exchanges[dr]:
            key = COST[hub][i], factor(a)[1][b][i]
            payments[key] = payments.get(key, 0) + k
        if native:
            require(len(native) == 8 and all(type(k) is int for k in native), "native prices")
            bound += native_price(c, h, tuple(native))
            for j, z in zip(sites, native):
                coverage[j] += z
        require(len({p for p, _, _ in portals}) == len(portals), "duplicate port")
        port_prices = {p: (alpha, beta) for p, alpha, beta in portals}
        if payments:
            port_prices.setdefault(port, (0, 0))
        for p, (alpha, beta) in port_prices.items():
            require(0 <= p < 8 and type(alpha) is int and type(beta) is int, "port price")
            pairs = local(c, h, sites, p, lo, hi, target, tlo[line], thi[line])
            if not pairs:
                return -1
            tab = bid_table(c, p)
            terms = tuple((d, t, k) for (d, t), k in payments.items()) if p == port else ()
            bound += max(alpha * m + beta * e + sum(k * charge(d, tab[m][t] - e) for d, t, k in terms)
                         for m, e in pairs)
            for j, z in enumerate(sites):
                coverage[z] += beta if j == p else alpha
    # Complete every cell coefficient to the common scale on its integer box.
    for w, lower, upper in zip(coverage, lo, hi):
        bound += (scale - w) * (upper if w < scale else lower)
    return bound // scale

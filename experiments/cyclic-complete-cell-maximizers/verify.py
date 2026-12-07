"""Finite sign checks for the equality-case propagation proof."""
import argparse
import re
from collections import Counter
from functools import cmp_to_key
from html import unescape
from itertools import combinations
from math import comb, prod
from urllib.request import urlopen


def check(condition, message):
    if not condition:
        raise ValueError(message)


def mask(labels):
    return sum(1 << i for i in labels)


def changes(word, n):
    return ((word ^ (word >> 1)) & ((1 << (n - 1)) - 1)).bit_count()


def cyclic_count(d, n):
    def choose(m, k):
        return comb(m, k) if 0 <= k <= m else 0

    return (choose(d, n - d) + choose(d - 1, n - d - 1)
            + sum(comb(n - 1, j) for j in range(d - 1)))


def minors(r, n, displacement=0):
    # First r-1 rows are Vandermonde. Move one entry of the final row.
    t = [4 ** j for j in range(n)]
    height = [x ** (r - 1) for x in t]
    height[r - 1] -= displacement * prod(t[r - 1] - x for x in t[:r - 1])

    def vandermonde(indices):
        return prod(t[b] - t[a] for a, b in combinations(indices, 2))

    signs = {}
    for basis in combinations(range(n), r):
        det = sum((-1) ** (r - 1 + i) * height[x]
                  * vandermonde(basis[:i] + basis[i + 1:])
                  for i, x in enumerate(basis))
        signs[basis] = (det > 0) - (det < 0)
    return signs


def circuits(signs, r, n):
    # The deformed matrices have Vandermonde rank r-1 on every r-1 columns.
    out = []
    for basis, sign in signs.items():
        if sign == 0:
            out.append((mask(basis), mask(basis[::2])))
    for labels in combinations(range(n), r + 1):
        cofactors = [(-1) ** i * signs[labels[:i] + labels[i + 1:]]
                     for i in range(r + 1)]
        if all(cofactors):
            out.append((mask(labels), mask(x for x, v in zip(labels, cofactors) if v > 0)))
    return out


def topes(circuit_list, n):
    return {t for t in range(1 << n)
            if all((t & support) not in (pos, support ^ pos)
                   for support, pos in circuit_list)}


def complete(topeset, labels):
    return {t for t in topeset if all(t ^ (1 << j) in topeset for j in labels)}


def check_fibers(topeset, n):
    labels = set(range(n))
    cells = complete(topeset, labels)
    for j in labels:
        bit = 1 << j
        deletion = {t & ~bit for t in topeset}
        contraction = {t for t in topeset if (t & bit) == 0 and (t | bit) in topeset}
        image = {t & ~bit for t in cells}
        double = {t for t in cells if (t & bit) == 0 and (t | bit) in cells}
        check(image <= complete(deletion, labels - {j}), "deletion projection")
        check(double <= complete(contraction, labels - {j}), "contraction projection")
        check(len(cells) == len(image) + len(double), "fiber multiplicities")


def edge_set(order):
    return {frozenset((a, b)) for a, b in zip(order, order[1:] + order[:1])}


def inseparability(labels, circuit_list):
    allowed = mask(labels)
    sub = [(s, p) for s, p in circuit_list if s & allowed == s]
    edges = set()
    for i, j in combinations(labels, 2):
        pair = (1 << i) | (1 << j)
        products = {(p & pair).bit_count() % 2 for s, p in sub if s & pair == pair}
        if len(products) == 1:
            edges.add(frozenset((i, j)))
    return edges


def tuple_orientation(cycle, a, b, c):
    n = len(cycle)
    return (cycle.index(b) - cycle.index(a)) % n < (cycle.index(c) - cycle.index(a)) % n


def read_cycle(labels, edges):
    start = min(labels)
    tour = [start]
    while len(tour) < len(labels):
        tail = tour[-1]
        candidates = [x for x in labels if x not in tour and frozenset((tail, x)) in edges]
        check(candidates, "broken cycle")
        tour.append(min(candidates))
    check(edge_set(tour) == edges, "extra or missing inseparability edge")
    return tour


def check_gluing(r, order, flipped):
    n = len(order)
    labels = list(range(n))
    signs = {}
    for basis in combinations(labels, r):
        inversions = sum(order.index(a) > order.index(b) for a, b in combinations(basis, 2))
        signs[basis] = (-1) ** (inversions + (mask(basis) & flipped).bit_count())
    cs = circuits(signs, r, n)
    charts = []
    for j in labels:
        rest = [x for x in labels if x != j]
        chart = read_cycle(rest, inseparability(rest, cs))
        if j:
            triple = [x for x in labels if x not in (0, j)][:3]
            if tuple_orientation(charts[0], *triple) != tuple_orientation(chart, *triple):
                chart.reverse()
        charts.append(chart)

    def orientation(a, b, c):
        values = {tuple_orientation(charts[j], a, b, c) for j in labels if j not in (a, b, c)}
        check(len(values) == 1, "incompatible orientations on overlap")
        return values.pop()

    glued = [0] + sorted(labels[1:], key=cmp_to_key(
        lambda x, y: 0 if x == y else (-1 if orientation(0, x, y) else 1)))
    check(edge_set(glued) == edge_set(order), "lost cyclic order")
    q = {b: v * (-1) ** sum(glued.index(x) > glued.index(y) for x, y in combinations(b, 2))
         for b, v in signs.items()}
    t = [1]
    for j in labels[1:]:
        ratios = {q[tuple(sorted(s + (0,)))] * q[tuple(sorted(s + (j,)))]
                  for s in combinations([x for x in labels if x not in (0, j)], r - 1)}
        check(len(ratios) == 1, "nonconstant exchange ratio")
        t.append(ratios.pop())
    check(len({v * prod(t[i] for i in b) for b, v in q.items()}) == 1, "lost basis signs")


def check_catalog(r, n, expected):
    url = f"https://finschi.com/math/om/?card={n}&filter=nondeg&p=catom&rank={r}"
    with urlopen(url, timeout=15) as response:
        page = unescape(response.read().decode("utf-8"))
    rows = re.findall(rf"IC\({n},{r},\s*(\d+)\) = ([+-]+)", page)
    check([int(num) for num, _ in rows] == list(range(1, expected + 1)), "catalog row IDs")
    bases = sorted(combinations(range(n), r), key=lambda b: tuple(reversed(b)))
    counts = Counter()
    winners = []
    for num, signs in rows:
        check(len(signs) == len(bases), "catalog basis count")
        chirotope = dict(zip(bases, (1 if s == "+" else -1 for s in signs)))
        cells = complete(topes(circuits(chirotope, r, n), n), range(n))
        check(len(cells) % 2 == 0, "antipodal pairing")
        counts[len(cells) // 2] += 1
        if len(cells) == 2 * cyclic_count(r - 1, n):
            winners.append((num, signs))
    check(max(counts) == cyclic_count(r - 1, n), "catalog maximum")
    check(winners == [(str(expected), "+" * len(bases))], "catalog equality case")
    print(f"Rank {r} on {n} labels, projective cell frequencies:", sorted(counts.items()))


def main():
    parameters = [(3, 5), (3, 6), (3, 7), (4, 7), (4, 8), (5, 8), (5, 9),
                  (5, 10), (6, 11)]
    for r, n in parameters:
        signs = minors(r, n)
        check(set(signs.values()) == {1}, "moment-curve orientation")
        ts = topes(circuits(signs, r, n), n)
        check(ts == {t for t in range(1 << n) if changes(t, n) < r}, "variation model")
        check(len(complete(ts, range(n))) == 2 * cyclic_count(r - 1, n), "cyclic complete cells")
        check_fibers(ts, n)
    print("Cyclic counts and deletion/contraction fibers verified on", len(parameters), "arrangements")

    for r, n in [(3, 7), (4, 8), (5, 9), (6, 10)]:
        order = list(range(1, n, 2)) + list(reversed(range(0, n, 2)))
        check_gluing(r, order, mask(range(1, n, 3)))
        baseline = topes(circuits(minors(r, n), r, n), n)
        for move in (1, 2):
            signs = minors(r, n, move)
            changed = {b: v for b, v in signs.items() if v != 1}
            check(changed == {tuple(range(r)): 1 - move}, "control determinant pattern")
            cs = circuits(signs, r, n)
            ts = topes(cs, n)
            cc = complete(ts, range(n))
            check(len(cc) < len(complete(baseline, range(n))), "noncyclic control tied")
            if move == 1:
                check(ts < baseline, "proper weak-map image")
            else:
                check(len(ts) == len(baseline) and ts != baseline, "basis mutation")
                edges = inseparability(range(n), cs)
                check(len(edges) != n or any(sum(x in edge for edge in edges) != 2
                                             for x in range(n)), "mutant retained cyclic graph")
                check_fibers(ts, n)
    print("Four relabeled/reoriented circle and basis reconstructions; eight strict controls")

    words = 0
    for r in range(3, 11):
        for length in range(1, r + 1):
            for w in range(1 << length):
                distance_one = [w] + [w ^ (1 << i) for i in range(length)]
                check(min(changes(v, length) for v in distance_one) <= r - 3, "circuit cover")
                words += 1
        w = mask(range(0, r + 1, 2))
        check(min(changes(w ^ (1 << i), r + 1) for i in range(r + 1)) > r - 3,
              "support-size negative control")
    print("Short-circuit cover verified on", words, "words; eight oversized controls rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", action="store_true", help="also recount three public catalogs")
    options = parser.parse_args()
    main()
    if options.catalog:
        check_catalog(3, 6, 4)
        check_catalog(4, 7, 11)
        check_catalog(5, 8, 135)

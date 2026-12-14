"""Replay all rooted fiber-exchange certificates using integer arithmetic."""
import gzip
import json
import sys
from itertools import combinations_with_replacement
from pathlib import Path

from cores import SQUARE, solver, validate_weight
from exchange import evaluation, initial, lines, local
from factor import ADJ, EDGES, bid_table, budget_orbits, factor, native_price, require

TARGET = 71
REPRESENTATIVES = (0, 1, 2, 3, 4, 6)


def audit_symmetry():
    edges = {frozenset(e) for e in EDGES}
    for a, b in ((3, 5), (5, 7)):
        perm = list(range(8))
        perm[a], perm[b] = perm[b], perm[a]
        require({frozenset((perm[i], perm[j])) for i, j in EDGES} == edges,
                "twin transposition")

    def rep(x):
        return 3 if x in (5, 7) else x

    return {8 * min(rep(i), rep(j)) + max(rep(i), rep(j))
            for i in range(8) for j in range(8)}


def verify_root(root, record, target):
    bank, trees = record
    for w in bank:
        validate_weight(root, w)
    a, b = divmod(root, 8)
    cases = [(u, v) for u in budget_orbits(a) for v in budget_orbits(b)
             if a != b or u <= v]
    require(len(trees) == len(cases), "missing fiber-budget case")
    geometry = list(lines(root))
    leaves = 0

    for (u, v), tree in zip(cases, trees):
        def visit(node, lo, hi, tlo, thi):
            nonlocal leaves
            if node[0] == "cut":
                _, site, mid, left, right = node
                require(type(site) is int and 0 <= site < 80 and type(mid) is int, "cut")
                if site < 64:
                    require(lo[site] <= mid < hi[site], "cell cut")
                    l, h = lo.copy(), hi.copy()
                    l[site], h[site] = mid + 1, mid
                    visit(left, lo, h, tlo, thi)
                    visit(right, l, hi, tlo, thi)
                else:
                    j = site - 64
                    require(tlo[j] <= mid < thi[j], "line cut")
                    l, h = tlo.copy(), thi.copy()
                    l[j], h[j] = mid + 1, mid
                    visit(left, lo, hi, tlo, h)
                    visit(right, lo, hi, l, thi)
                return
            leaves += 1
            if node[0] == "empty":
                _, line, port = node
                require(0 <= line < 16 and 0 <= port < 8, "empty-domain indices")
                _, c, _, sites = geometry[line]
                require(not local(c, (u + v)[line], sites, port, lo, hi, target,
                                  tlo[line], thi[line]), "nonempty port domain")
            else:
                upper = evaluation(root, u, v, target, bank, node, lo, hi, tlo, thi)
                require(upper < target, f"uncovered mass at root {root}: {upper}")

        lo, hi = initial(root, u, v)
        visit(tree, lo, hi, [0] * 16, [target] * 16)
    return len(cases), leaves


def must_reject(action, label):
    try:
        action()
    except ValueError:
        return
    raise ValueError(f"negative control accepted: {label}")


def controls():
    # For target 1, two off-port pebbles can still require six pebbles at port 4.
    target, port = 1, 4
    require(bid_table(target, port)[2][1] == 6, "single-pebble port quote")
    can = solver(ADJ, target, 1)
    witness = None
    for i, j in combinations_with_replacement([v for v in range(8) if v != port], 2):
        stock = [0] * 8
        stock[i] += 1
        stock[j] += 1
        stock[port] = 5
        if not can(tuple(stock)):
            stock[port] += 1
            require(can(tuple(stock)), "six-pebble completion")
            witness = (i, j)
            break
    require(witness is not None, "five-pebble bid must fail somewhere")
    can.cache_clear()
    # Check a two-delivery bid using the full move relation at every placement of two
    # off-port pebbles. This exercises two demands sharing a port stock.
    two = solver(ADJ, target, 2)
    for i, j in combinations_with_replacement([z for z in range(8) if z != port], 2):
        stock = [0] * 8
        stock[i] += 1
        stock[j] += 1
        stock[port] = bid_table(target, port)[2][2]
        require(two(tuple(stock)), "two-delivery quote")
    two.cache_clear()
    # At yield zero, direct losing corners give a second way to price the stock.
    for c in REPRESENTATIVES:
        corners, _ = factor(c)
        for shift in range(8):
            price = tuple((j + shift) % 8 for j in range(8))
            direct = max(sum(a * b for a, b in zip(x, price)) for x in corners)
            require(native_price(c, 0, price) == direct, "zero-yield stock price")
    bad = [0] * 64
    bad[0], bad[63] = 2, 1
    must_reject(lambda: validate_weight(1, bad), "disconnected fringe")
    must_reject(lambda: verify_root(9, [[], []], TARGET), "omitted budget")
    u = budget_orbits(1)[-1]
    lo, hi = initial(9, u, u)
    blank = [1, [], [[], []], [[[], []] for _ in range(16)]]
    must_reject(lambda: require(evaluation(9, u, u, TARGET, [], blank, lo, hi,
                                            [0] * 16, [TARGET] * 16) < TARGET, "unpaid exposure"),
                "erased dual prices")
    require(all(len(set(adj)) == len(adj) for adj in SQUARE), "product adjacency")


def main():
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("bounds.json.gz")
    data = json.loads(gzip.decompress(cert_path.read_bytes()))
    require(type(data["target"]) is int and data["target"] == TARGET, "theorem threshold")
    roots = audit_symmetry()
    require(roots == {8 * a + b for a, b in combinations_with_replacement(REPRESENTATIVES, 2)}
            and set(data["roots"]) == {str(r) for r in roots}, "root coverage")
    for r in REPRESENTATIVES:
        factor(r)
    controls()
    root = 0
    stuck = tuple(int(i != root) for i in range(64))
    require(sum(stuck) == 63 and not solver(SQUARE, root, 1)(stuck), "lower witness")
    cases = leaves = 0
    for r in sorted(roots):
        n, k = verify_root(r, data["roots"][str(r)], TARGET)
        cases += n
        leaves += k
    print(f"PASS: 64 labelled roots, {len(roots)} representatives, {cases} budget pairs, "
          f"{leaves} exact leaves. 64 <= pi(L1 square L1) <= {TARGET}. Negative controls passed.")


if __name__ == "__main__":
    main()

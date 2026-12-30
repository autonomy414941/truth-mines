"""Exact integer audit of the convolution circuit decomposition.

No floating-point operations. The group law is XOR. Each wire carries both
its directly evaluated measure and an independently propagated certificate.
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from random import Random


def add(a, b):
    out = a.copy()
    for x, v in b.items():
        out[x] = out.get(x, 0) + v
    return {x: v for x, v in out.items() if v}


def mul(a, b):
    out = defaultdict(int)
    for x, v in a.items():
        for y, w in b.items():
            out[x ^ y] += v * w
    return {x: v for x, v in out.items() if v}


def diffuse(a, d):
    return d * max(a.values(), default=0) <= sum(a.values())


def clip(a, d):
    assert all(w > 0 for w in a.values())
    k = sorted(a.values(), reverse=True)[d - 1] if len(a) >= d else 0
    small = {x: w - k for x, w in a.items() if w > k}
    source = {x: min(w, k) for x, w in a.items() if k}
    assert add(small, source) == a and len(small) < d and diffuse(source, d)
    return small, source


def merge(c, e):
    return {i: add(c.get(i, {}), e.get(i, {})) for i in c.keys() | e.keys()}


def subst(c, tags):
    out = {}
    for i, v in c.items():
        out = add(out, mul(tags[i], v))
    return out


def leaf(x, w=1):
    return {x: w}, {x: w}, {}, {}


def gate(left, right, op, tags, d):
    # tuples give direct measure, untagged remainder, paired part, and contexts
    f, a, b, c = left
    g, u, v, w = right
    if op == 0:
        z, raw, good, ctx = add(f, g), add(a, u), add(b, v), merge(c, w)
    else:
        z, raw = mul(f, g), mul(a, u)
        # Children can be the same wire. No independence of distinct gates.
        good = add(mul(b, g), add(mul(add(a, subst(c, tags)), v),
                                  mul(subst(c, tags), subst(w, tags))))
        ctx = merge({i: mul(q, u) for i, q in c.items()},
                    {i: mul(q, a) for i, q in w.items()})
    s, new = clip(raw, d)
    if new:
        assert len(new) <= d ** 2
        ctx[len(tags)] = {0: 1}
        tags.append(new)
    assert z == add(s, add(good, subst(ctx, tags)))
    return z, s, good, ctx


def finish(wire, tags, d, target, hit):
    z, sparse, paired, ctx = wire
    for i, v in ctx.items():
        a, b = clip(v, d)
        sparse = add(sparse, mul(tags[i], a))
        paired = add(paired, mul(tags[i], b))
    assert z == add(sparse, paired)
    assert len(sparse) <= d + len(tags) * d ** 3
    assert d ** 2 * sum(paired.get(x, 0) for x in target) <= hit * sum(paired.values())
    assert d ** 2 * len(z.keys() & target) <= (
        d ** 2 * len(sparse) + hit * sum(z.values()))
    if z.keys() <= target and hit < d ** 2:
        assert not paired
    return bool(paired)


def test_constant(n, target, d):
    counts = Counter()
    sets = list(combinations(range(1 << n), d))
    for a, b in combinations_with_replacement(sets, 2):
        counts[sum((x ^ y) in target for x in a for y in b)] += 1
    return max(counts), sum(counts.values())


def exhaustive():
    # Ordered straight-line programs modulo commutativity of each gate.
    target = {0, 1, 2}
    tests = {d: test_constant(2, target, d)[0] for d in (2, 3)}
    assert tests == {2: 4, 3: 7}  # d=2 tests can fail through repeated sums
    count = good = shared = 0
    for d in (2, 3):
        def visit(wires, tags, depth):
            nonlocal count, good, shared
            if not depth:
                return
            for i, j in combinations_with_replacement(range(len(wires)), 2):
                for op in range(2):
                    new_tags = tags.copy()
                    node = gate(wires[i], wires[j], op, new_tags, d)
                    good += finish(node, new_tags, d, target, tests[d])
                    count += 1
                    shared += (i == j and i >= 4)
                    visit(wires + [node], new_tags, depth - 1)
        visit([leaf(x) for x in range(4)], [], 3)
    assert count == 2 * (20 + 20 * 30 + 20 * 30 * 42)
    print("exhaustive DAG prefixes", count, "same internal operand", shared,
          "nonzero paired outputs", good)


def signed():
    rng = Random(9052)
    tested = pairs = cancelled = flats = 0
    for d in (3, 4):
        target = {0, 1, 2, 4}
        best, k = test_constant(3, target, d)
        assert best < d ** 2
        flats += k
        for _ in range(120):
            tags = []
            wires = [leaf(x, 1 + rng.randrange(4)) for x in range(8)]
            actual = [w[0] for w in wires]
            # Make two diffuse inputs, then square a shared signed intermediate.
            schedule = [(0, 1, 0), (2, 3, 0), (8, 9, 0), (10, 10, 1)]
            for j in range(12, 32):
                schedule.append((j - 1, rng.randrange(j), int(rng.random() < 0.38)))
            for i, j, op in schedule:
                node = gate(wires[i], wires[j], op, tags, d)
                second = actual[j]
                if not op and rng.randrange(2):
                    second = {x: -w for x, w in second.items()}
                y = (mul if op else add)(actual[i], second)
                assert all(abs(w) <= node[0].get(x, 0) for x, w in y.items())
                pairs += finish(node, tags, d, target, best)
                tested += 1
                cancelled += (sum(map(abs, y.values())) < sum(node[0].values()))
                actual.append(y)
                wires.append(node)
    print("flat source pairs", flats, "signed gate tests", tested,
          "nonzero paired outputs", pairs, "strict cancellation", cancelled)


def field_product(x, y):
    # Polynomial basis modulo t^10 + t^3 + 1.
    v = 0
    while y:
        if y & 1:
            v ^= x
        y >>= 1
        x <<= 1
        if x >= 1024:
            x ^= 1033
    return v


def sidon():
    # No reliance on a field construction theorem. Certify every pair directly.
    points = [x + 1024 * field_product(field_product(x, x), x) for x in range(1024)]
    sums = {x ^ y for x, y in combinations(points, 2)}
    m = len(points)
    assert 0 not in sums and len(sums) == m * (m - 1) // 2
    # Distinct translates meet in <=2 points. Two full rows are impossible
    # in any 3 by 3 test. The diagonal example attains seven hits.
    seq = points[:3]
    assert sum((x ^ y) in points for x, y in product(seq, repeat=2)) == 7
    d = 3
    s = (m - d + d ** 3 - 1) // d ** 3
    assert d + (s - 1) * d ** 3 < m <= d + s * d ** 3
    print("Sidon set", m, "distinct pair sums", len(sums),
          "exact test 7/9, certified gates >=", s)


def necessity():
    # Many errors in tiny relative L1 are allowed, huge cancellation is not
    # controlled by a bound on the number of bits per coefficient.
    h = {0: 1, 1: -1}
    a, b = h, {0: 1, 1: 1}
    for _ in range(4):
        a, b = mul(a, a), mul(b, b)
    assert a == {0: 32768, 1: -32768}
    assert sum(b.values()) == 65536
    z = add(add(a, {1: 32768}), {0: -32767})
    assert z == {0: 1}
    # The same subcircuit subtracted from itself can have arbitrary mass.
    assert not add(a, {x: -w for x, w in a.items()})
    print("exact singleton via cancellation, parse mass", sum(b.values()) + 65535)


if __name__ == "__main__":
    exhaustive()
    signed()
    sidon()
    necessity()

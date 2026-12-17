from itertools import combinations
from collections import Counter

PRIME = 1_000_000_007
N = 8


def matchings(edges, vertices=tuple(range(N))):
    if not vertices:
        yield set()
        return
    a, *rest = vertices
    for i, b in enumerate(rest):
        if (a, b) in edges:
            for tail in matchings(edges, tuple(rest[:i] + rest[i+1:])):
                yield tail | {(a, b)}


def compile_elimination(rows, p):
    pivot = []
    computation = []
    for a in rows:
        a = list(a)
        coefficients = []
        for j, b in pivot:
            c = a[j]
            coefficients.append(c)
            if c:
                a = [(x-c*y) % p for x, y in zip(a, b)]
        j = next((j for j, x in enumerate(a) if x), None)
        if j is None:
            computation.append((coefficients, 0))
        else:
            inverse = pow(a[j], -1, p)
            computation.append((coefficients, inverse))
            pivot.append((j, [x*inverse % p for x in a]))
    return computation, len(pivot)


def patterns(steps):
    rhs, prefix = [], []
    def recur(i):
        if i == len(steps):
            yield prefix
            return
        c, inv = steps[i]
        offset = sum(x*y for x, y in zip(c, rhs)) % 3
        if not inv:
            if offset != 2:
                prefix.append(offset)
                yield from recur(i+1)
                prefix.pop()
        else:
            for val in ([0] if i == 0 else [0, 1]):
                rhs.append((val-offset)*inv % 3)
                prefix.append(val)
                yield from recur(i+1)
                prefix.pop()
                rhs.pop()
    yield from recur(0)


def fits(plan, pattern):
    rhs = []
    for (c, inv), target in zip(plan, pattern):
        val = (target - sum(x*y for x, y in zip(c, rhs))) % PRIME
        if inv:
            rhs.append(val*inv % PRIME)
        elif val:
            return False
    return True


def add(a, b, scale=1):
    for e, c in b.items():
        a[e] = a.get(e, 0) + scale*c
        if not a[e]:
            del a[e]
    return a


def signed(plus, minus):
    return add(dict.fromkeys(map(tuple, plus), 1), dict.fromkeys(map(tuple, minus), 1), -1)


def edge(u, v):
    return tuple(sorted((u, v)))


def verify_projection(edges, z=4, r=5, s=6):
    # A projected edge difference lifts to one or two quadrilateral swaps.
    def lift_step(e, f):
        a, = set(e) & set(f)
        u, = set(e) - {a}
        v, = set(f) - {a}
        assert edge(v, z) in edges and edge(u, z) in edges
        return signed([e, edge(v, z)], [f, edge(u, z)])

    ref = edge(r, s)
    expansion = {}
    for e in sorted(edges):
        if z in e:
            continue
        if e == ref:
            expansion[e] = {}
        elif set(e) & set(ref):
            expansion[e] = lift_step(e, ref)
        else:
            mid = edge(e[0], r)
            assert mid in edges
            expansion[e] = add(lift_step(e, mid), lift_step(mid, ref))

    swaps = 0
    for vertices in combinations(range(N), 4):
        configs = tuple(matchings(edges, vertices))
        for m, m2 in combinations(configs, 2):
            v = signed(m, m2)
            w = {}
            for e, c in v.items():
                if z not in e:
                    add(w, expansion[e], c)
            if w != v:
                raise RuntimeError((edges, z, r, s, v, w))
            swaps += 1
    return swaps


def verify_three_anchor_obstruction():
    edges = {e for e in combinations(range(N), 2) if e[1] >= 5}
    edges.update([(1, 2), (1, 3), (2, 4), (3, 4)])
    red = "05 06 07 12 13 15 24 26 34 36 45"
    blue = "16 25 35 46"
    def parse(text):
        return tuple(tuple(map(int, word)) for word in text.split())
    w = dict.fromkeys(parse(red), 1)
    w.update(dict.fromkeys(parse(blue), 2))
    def label(m):
        return sum(w.get(e, 0) for e in m) % 3
    ms = tuple(matchings(edges))
    labels = Counter(map(label, ms))
    lhs = ["05 17 26 34", "06 15 27 34", "07 16 25 34"]
    rhs = ["05 16 27 34", "06 17 25 34", "07 15 26 34"]
    aa, bb = [parse(x) for x in lhs], [parse(x) for x in rhs]
    if (labels != Counter({0: 18, 1: 12}) or
        any(set(x) not in ms or label(x) != 0 for x in aa) or
        any(set(x) not in ms or label(x) != 1 for x in bb) or
        Counter(e for x in aa for e in x) != Counter(e for x in bb for e in x)):
        raise RuntimeError("invalid three-anchor obstruction")


def run():
    verify_three_anchor_obstruction()
    missing = tuple(combinations(range(4), 2))
    complete = set(combinations(range(N), 2))
    total = 0
    swaps = 0
    for mask in range(64):
        edges = complete - {e for j, e in enumerate(missing) if mask >> j & 1}
        swaps += verify_projection(edges)
        rows = [[int(e in m) for e in sorted(edges)] for m in matchings(edges)]
        modular, _ = compile_elimination(rows, 3)
        rational, rank = compile_elimination(rows, PRIME)
        if rank > 21 or 5**11 >= PRIME:
            raise RuntimeError('Hadamard bound')
        for labels in patterns(modular):
            if not fits(rational, labels):
                raise RuntimeError((mask, tuple(labels)))
            total += 1
    if total != 37_206:
        raise RuntimeError(total)
    print('64 templates, 37206 normalized patterns; all real-affine lifts; '+str(swaps)+' integer swap expansions')


if __name__ == '__main__':
    run()


"""Checks for the deleted tensor differential of GKK, Conjectures 4.12-13.

Run with Python 3.10+ and assertions enabled. Only the standard library
is needed. Sizes up to four include every signed minor. The larger tests
build witnesses and inspect the original (unrestricted) rows directly.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

if not __debug__:
    raise RuntimeError("Checks require assertions")


def labels(n):
    nodes = range(n)
    return ([(i, i, j) for i, j in product(nodes, repeat=2) if i != j]
            + list(combinations(nodes, 3)))


def edge(*v):
    return tuple(sorted(v))


def boundary(row):
    """Tensor differential first, then remove the pure squares.

    Variables are encoded by signed integers, positive for norms and
    negative for differences. The sign in a matrix entry is separate.
    """
    out = {}
    degree = 0
    for i, m in sorted(Counter(row).items()):
        col = sorted(row)
        col.remove(i)
        if col[0] != col[1]:
            variable = (i+1) if m % 2 == 0 else -(i+1)
            out[tuple(col)] = ((-1)**degree, variable)
        degree += m
    return out


def forest(vertices, roots, word):
    """Each pair is parent, child. A child becomes an available parent."""
    children = sorted(set(vertices) - set(roots))
    assert len(children) == len(word)
    if not word:
        return []
    future = Counter(word)
    who = next(i for i in roots if future[i])
    steps = []
    for child in children:
        if future[child]:
            steps.append((who, child))
            future[who] -= 1
            who = child
    leaves = [v for v in children if v not in word]
    assert len(leaves) == sum(future.values())
    return steps + list(zip(future.elements(), leaves))


def triangles(vertices, word):
    """Return triangular steps and unused tree for a maximum minor."""
    n = len(vertices)
    assert len(word) == comb(n-1, 2)
    if n < 3:
        return [], sorted(combinations(sorted(vertices), 2))
    freq = Counter(word)
    v = min(vertices, key=lambda i: (freq[i], i))
    other = [i for i in vertices if i != v]
    factors = [u for u in word if v != u]
    cut = comb(n-2, 2)
    inside, tree = triangles(other, factors[:cut])
    steps = []
    excess = factors[cut:]
    roots = {excess[0] if excess else other[0]}
    for _ in range(freq[v]):
        col = next(ab for ab in tree if len(roots.intersection(ab)) == 1)
        tree.remove(col)
        roots.update(col)
        steps.append((edge(v, *col), col))
    steps.extend(inside)
    for a, b in forest(other, roots, excess):
        steps.append((edge(v, a, b), edge(v, b)))
    return steps, tree + [edge(v, i) for i in sorted(roots)]


def allocate(nodes, counts):
    """A bipartite matching by alternating paths."""
    owners = {}

    def place(i, seen):
        for j in nodes:
            col = edge(i, j)
            if i == j or col in seen:
                continue
            seen.add(col)
            if col not in owners or place(owners[col], seen):
                owners[col] = i
                return True
        return False

    for i in nodes:
        for _ in range(counts[i]):
            assert place(i, set())
    return owners


def trim(steps, word):
    want = Counter(word)
    out = []
    for row, col in steps:
        single = list(row)
        for x in col:
            single.remove(x)
        i, = single
        if want[i]:
            want[i] -= 1
            out.append((row, col))
    assert not any(want.values())
    return out


def witness(a, b):
    norm = [i for i, x in enumerate(a) if x]
    free = [i for i, x in enumerate(a) if not x]
    m = len(free)
    owners = allocate(norm, [max(0, x-m) for x in a])
    first = [((i, i, sum(col)-i), col) for col, i in owners.items()]
    word = [i for i, count in enumerate(b) for _ in range(count)]
    if m == 0:
        assert not word
        return first

    def take(k):
        portion = word[:k]
        del word[:k]
        return portion, portion + [free[0]]*(k-len(portion))

    part, padded = take(comb(m-1, 2))
    main, unused = triangles(free, padded)
    assert len(unused) == m-1
    later = trim(main, part)
    for i in norm:
        c = min(m, a[i])
        part, padded = take(m-c)
        roots = (free if not padded else
                 [padded[0]] + [j for j in free if j != padded[0]])[:c]
        first.extend(((i, i, j), edge(i, j)) for j in roots)
        block = [(edge(i, u, v), edge(i, v)) for u, v in forest(free, roots, padded)]
        later.extend(trim(block, part))

    available = [col for col in combinations(norm, 2) if col not in owners]
    assert len(word) <= len(available)
    later.extend((edge(*col, w), col) for col, w in zip(available, word))
    return first + later


def check(a, b):
    rows, cols = set(), set()
    factors = Counter()
    steps = witness(a, b)
    for row, col in reversed(steps):
        assert len(set(row)) > 1 and edge(*row) not in rows
        assert col not in cols and col[0] < col[1]
        assert min(row) >= 0 and max(row) < len(a)
        entries = boundary(row)
        assert cols.isdisjoint(entries)
        sign, x = entries[col]
        assert abs(sign) == 1
        factors[x] += 1
        rows.add(edge(*row))
        cols.add(col)
    assert len(rows) == len(cols) == sum(a)+sum(b)
    for i in range(len(a)):
        assert factors[i+1] == a[i] and factors[-i-1] == b[i]


def vectors(slots, bound):
    if not slots:
        yield ()
    else:
        for i in range(bound+1):
            for v in vectors(slots-1, bound-i):
                yield (i,) + v


def predicted(n):
    t = comb(n, 2)
    for a in vectors(n, t):
        s = sorted(a, reverse=True)
        if any(sum(s[:i]) > t-comb(n-i, 2) for i in range(1, n+1)):
            continue
        u = a.count(0)
        for small in vectors(u, min(t, t+1-u)-sum(a)):
            it = iter(small)
            b = tuple(next(it) if j == 0 else 0 for j in a)
            yield a, b


def direct(n):
    """Laplace recursion, adding signs before testing the support.

    Calculated in the universal ring Z[v_i,t_i]/(v_i t_i).
    """
    rows = [boundary(x) for x in labels(n)]
    columns = list(combinations(range(n), 2))
    observed = set()
    sizes = [0]*(len(columns)+1)
    survivors = [0]*len(sizes)

    def expand(selection, rest, variables, sign):
        if not selection:
            yield sign, tuple(sorted(variables))
            return
        row, *others = selection
        for col, (row_sign, var) in rows[row].items():
            if col not in rest or -var in variables:
                continue
            j = rest.index(col)
            yield from expand(others, rest[:j]+rest[j+1:], variables+[var],
                              sign*row_sign*(-1)**j)

    for e in range(1+len(columns)):
        for subrows in combinations(range(len(rows)), e):
            for subcols in combinations(columns, e):
                sizes[e] += 1
                terms = Counter()
                for sign, word in expand(subrows, subcols, [], 1):
                    terms[word] += sign
                nonzero = [(w, x) for w, x in terms.items() if x]
                if nonzero:
                    survivors[e] += 1
                    assert len(nonzero) == 1
                    w = nonzero[0][0]
                    observed.add((tuple(w.count(i+1) for i in range(n)),
                                  tuple(w.count(-i-1) for i in range(n))))
    assert sum(sizes) == comb(len(rows)+len(columns), len(columns))
    print("direct", n, "minors", sum(sizes), "survivors", survivors,
          "monomials", len(observed))
    return observed


def separation():
    """F_3[C_3^3] with x_i = sigma_i-1 is truncated at x_i^3."""
    monomial = (1, 1, 0)
    actual = set()
    for a, b in direct(3):
        if sum(a)+sum(b) != 2:
            continue
        powers = tuple(2*u+v for u, v in zip(a, b))
        if max(powers) < 3:
            actual.add(powers)
    assert all(any(x > y for x, y in zip(v, monomial)) for v in actual)
    # The undeleted columns 1^2 and 2^2 on cube rows 1^3 and 2^3.
    full = ((1, 0, 0), (0, 1, 0))
    assert tuple(map(sum, zip(*full))) == monomial
    print("deleted 2-minors exclude", monomial, "in characteristic three")


def sample(n, g):
    a = [0]*n
    active = set(g.sample(range(n), g.randrange(n+1)))
    pairs = list(combinations(range(n), 2))
    for col in pairs:
        i = g.choice(col)
        if i in active and g.randrange(5) != 0:
            a[i] += 1
    avail = [i for i in range(n) if not a[i]]
    b = [0]*n
    cap = len(pairs)-sum(a)-len(avail)+1
    if avail:
        choices = g.sample(avail, 1+g.randrange(len(avail)))
        for _ in range(g.choice([cap, g.randrange(cap+1)])):
            b[g.choice(choices)] += 1
    return a, b


if __name__ == "__main__":
    for n in range(1, 7):
        count = 0
        for a, b in predicted(n):
            check(a, b)
            count += 1
        assert count == (1, 3, 29, 512, 12899, 418672)[n-1]
        print("witnesses", n, count)
        if n <= 4:
            assert direct(n) == set(predicted(n))
    separation()
    rng = Random(412413)
    for n in (7, 9, 15, 28, 45):
        for _ in range(40):
            check(*sample(n, rng))
        print("larger", n, "40 verified")

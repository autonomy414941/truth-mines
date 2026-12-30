"""Exact small cases for functional-screening. No third-party packages."""

from collections import Counter
from itertools import combinations, product
from math import prod
from random import Random


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            break
        sub = (sub - 1) & mask


def sign(mask):
    return (-1) ** mask.bit_count()


def polynomial():
    """Compare direct evaluation, coefficients by support and partial inversion."""
    count = 0
    d, q = 3, 3
    full = (1 << d) - 1
    rng = Random(241)
    for p, h in product((2, 3, 5), range(4)):
        terms = []
        for _ in range(85):
            # A list of occurrences, allowing different variables in the same block.
            positions = [rng.randrange(d * q) for _ in range(rng.randrange(10))]
            terms.append((Counter(positions), rng.randrange(p)))
        for x in product(range(q), repeat=d):
            pos = [i * q + x[i] for i in range(d)]
            for a in product((1, 2), repeat=d):
                terms.append((Counter(dict(zip(pos, a))), rng.randrange(p)))
        for x in product(range(q), repeat=d):
            pos = [i * q + x[i] for i in range(d)]
            value = {}
            coefficients = Counter()
            ordinary = Counter()
            for mask in range(1 << d):
                hot = {pos[i] for i in range(d) if mask >> i & 1}
                value[mask] = sum(c for term, c in terms if term.keys() <= hot) % p
            for term, c in terms:
                if term.keys() == set(pos):
                    repeated = sum(1 << i for i in range(d) if term[pos[i]] > 1)
                    coefficients[repeated] += c
                for mask in range(1 << d):
                    # Direct ordinary coefficient after the indicated local differences.
                    if term.keys() - set(pos):
                        continue
                    if all((term[v] > 0 if mask >> i & 1 else term[v] == 1)
                           for i, v in enumerate(pos)):
                        ordinary[mask] += c
            direct = sum(sign(full ^ j) * value[j] for j in subsets(full))
            assert (direct - sum(coefficients.values())) % p == 0
            selected = [s for s in subsets(full) if s.bit_count() <= h]
            inverted = sum(sign(s ^ u) * ordinary[u] for s in selected for u in subsets(s))
            assert (inverted - sum(coefficients[s] for s in selected)) % p == 0
            count += 1
    return count


def allocations():
    """Leaf dependencies for two repeated positions in a three-vertex star."""
    rng = Random(567)
    count = 0
    # Each table is a polynomial on two two-letter blocks.
    # Its key is a pair of exponent pairs, one for each block.
    powers = [(0, 0, 0, 0)] + [a for a in product(range(4), repeat=4)
                               if 0 < sum(a) <= 3]
    slots = [0, 1]
    for p in (2, 3, 5):
        center = {(i, j): {a: rng.randrange(p) for a in powers}
                  for i, j in product(slots, repeat=2)}
        leaves = [{i: {a: rng.randrange(p) for a in powers} for i in slots} for _ in slots]
        # Multiply symbolically before choosing any letters.
        out = Counter()
        for (i, j), mid in center.items():
            for (a, u), (b, v), (c, z) in product(mid.items(), leaves[0][i].items(),
                                                    leaves[1][j].items()):
                if u and v and z:
                    out[tuple(a[t] + b[t] + c[t] for t in range(4))] += u * v * z
        for x, y in product(slots, repeat=2):
            def key(a, b):
                return (a * (1 - x), a * x, b * (1 - y), b * y)

            # A positive leaf allocation requires just one label per active position.
            def leaf(table, a, b):
                choices = product(slots if a else [None], slots if b else [None])
                return sum(table.get((a if u == 0 else 0, a if u == 1 else 0,
                                      b if v == 0 else 0, b if v == 1 else 0), 0)
                           for u, v in choices
                           if (u is None or u == x) and (v is None or v == y))

            for a, b in product(range(2, 5), repeat=2):
                h = a + b - 2
                total = 0
                for u, v in product(range(a + 1), range(b + 1)):
                    for i, j in product(range(a - u + 1), range(b - v + 1)):
                        assert sum(t > 0 for t in (u, v, i, j)) <= 2 * h
                        for (l, r), mid in center.items():
                            total += (leaf(leaves[0][l], u, v) * leaf(leaves[1][r], i, j)
                                      * mid.get(key(a - u - i, b - v - j), 0))
                assert (total - out[key(a, b)]) % p == 0
                count += 1
    return count


def anchors():
    """All ternary-valued tables on the binary three-cube and every anchor."""
    d, p = 3, 3
    words = range(1 << d)
    full = (1 << d) - 1
    code = [0, 3, 5, 6]
    count = 0
    coords = [[[(x & j) | (z & (full ^ j)) for j in words] for x in words] for z in words]
    for values in product(range(p), repeat=len(words)):
        m = sum(values[x] != 0 for x in code)
        support = sum(v != 0 for v in values)
        best = False
        total = 0
        for z in words:
            parts = []
            for x in words:
                row = [values[k] for k in coords[z][x]]
                for i in range(d):
                    for j in words:
                        if j >> i & 1:
                            row[j] = (row[j] - row[j ^ (1 << i)]) % p
                assert sum(row) % p == values[x]
                parts.append(row)
            for s in words:
                c = sum(parts[x][s] != 0 for x in code)
                n = sum(parts[x][s] != 0 for x in words)
                total += n
                if c * (2 ** d) >= m and n <= 3 ** d * support:
                    best = True
                assert all(parts[x][s] == parts[x & s][s] for x in words)
        assert total <= 2 ** d * 3 ** d * support and best
        count += 1
    # Negative control. Puncture the last letter of a [4,2] evaluation code.
    q = 5
    prefixes = {(a, (a + b) % q, (a + 2 * b) % q)
                for a, b in product(range(q), repeat=2)}
    assert len(prefixes) == q ** 2
    for u in product(range(q), repeat=3):
        for v in product(range(q), repeat=3):
            # x and z have the indicated first three letters. Last letters are immaterial.
            diff = sum(sign(15 ^ j) * (tuple(u[i] if j >> i & 1 else v[i]
                                               for i in range(3)) in prefixes)
                       for j in range(16))
            assert diff == 0
    return count


def screening():
    """Three independent tests on pairs of ternary syndrome letters."""
    p = 3
    rows = list(product(range(p), repeat=2))
    good = {}
    for u in rows:
        good[u] = {l for l in rows if sum(x * y for x, y in zip(u, l)) % p == 0}
    accepted = Counter()
    for v in product(rows, repeat=3):
        bad = sum(u != (0, 0) for u in v)
        survivors = list(product(*(good[u] for u in v)))
        assert len(survivors) * p ** bad == len(rows) ** 3
        if bad >= 2:
            for test in survivors:
                accepted[test] += 1
    assert min(accepted[test] for test in product(rows, repeat=3)) * p ** 2 <= 8 ** 3 + 3 * 8 ** 2
    # A nonzero test in a violated group need not reject the word.
    assert (1, 2) in good[1, 1]
    return len(rows) ** 3


def entropy():
    """Check the half-cut comparison with exact entropies in exponentiated form."""
    d = 4
    masks = [list(sum(1 << i for i in indices) for indices in combinations(range(d), k))
             for k in range(d + 1)]
    weights = (5, 1, -1, -5)
    # H_k = log2(n) - log2(B_k)/(12 n). The common denominator clears the
    # number of masks at each cardinality. Thus B_{k+1} / B_k encodes a drop.
    for mask in range(1, 1 << (1 << d)):
        omega = [x for x in range(1 << d) if mask >> x & 1]
        terms = []
        for layer in masks:
            c = 1
            for m in layer:
                bins = Counter(m & x for x in omega)
                c *= prod(n ** n for n in bins.values())
            terms.append(c ** (12 // len(layer)))
        assert all(terms[k] * terms[k + 2] >= terms[k + 1] ** 2 for k in range(d - 1))
        # The test heights are fixed, centered and symmetric. Compare to the
        # averages in the two halves, i.e. the heights (3, 3, -3, -3).
        left = right = 1
        for i, (a, b) in enumerate(zip(weights, (3, 3, -3, -3))):
            u, v = terms[i], terms[i + 1]
            if a < b:
                u, v = v, u
            left *= u ** abs(a - b)
            right *= v ** abs(a - b)
        assert left >= right
    return (1 << (1 << d)) - 1


def compiler():
    """Affine indicator, all Boolean inputs and a complete multilinear transform."""
    q = 4
    mul = (0, 2, 3, 1)  # Multiplication by Z modulo Z^2+Z+1 in the binary basis.
    code = {(a, b, a ^ b, a ^ mul[b]) for a, b in product(range(q), repeat=2)}
    for i, j in combinations(range(4), 2):
        assert len({(word[i], word[j]) for word in code}) == q * q

    def syndrome(bits):
        y = [0] * 4
        z = 0
        for i, a in product(range(4), range(q)):
            if bits >> (q * i + a) & 1:
                z ^= 1 << i
                y[i] ^= a
        return z | ((y[0] ^ y[1] ^ y[2]) << 4) | ((y[0] ^ mul[y[1]] ^ y[3]) << 6)

    target = 15
    all_syndromes = [syndrome(bits) for bits in range(1 << 16)]
    assert set(Counter(all_syndromes).values()) == {1 << 8}
    truth = [int(z == target) for z in all_syndromes]
    for p in (2, 3, 5):
        coeff = truth[:]
        for i in range(16):
            for j in range(1 << 16):
                if j >> i & 1:
                    coeff[j] = (coeff[j] - coeff[j ^ (1 << i)]) % p
        if p == 2:
            assert max(j.bit_count() for j, c in enumerate(coeff) if c) == 8
        for word in product(range(q), repeat=4):
            mon = sum(1 << (q * i + a) for i, a in enumerate(word))
            assert coeff[mon] == (word in code)
            assert truth[mon] == (word in code)
            assert all(truth[mon & ~(15 << (q * i))] == 0 for i in range(4))
        for trial in range(4):
            rng = Random(133 * p + trial)
            x = [rng.randrange(p) for _ in range(16)]
            value = sum(c * prod(x[i] for i in range(16) if j >> i & 1)
                        for j, c in enumerate(coeff) if c) % p
            v = [1] + [0] * 255
            for i in range(16):
                a = all_syndromes[1 << i]
                v = [((1 - x[i]) * v[j] + x[i] * v[j ^ a]) % p for j in range(256)]
            assert v[target] == value
    return len(truth)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("These checks require assertions")
    for test in (polynomial, allocations, anchors, screening, entropy, compiler):
        print(test.__name__, test())

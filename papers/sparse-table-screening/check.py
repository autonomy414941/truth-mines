"""Deterministic small checks for noisy support in coefficient tables.

Use only integers, including for the entropy estimates. Each assertion checks
a finite instance or a negative control. No tensor-price bound is simulated.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, prod
from random import Random


def test_deformation():
    total = 0
    for p in (2, 3, 5, 7, 11, 13):
        # Sum the polynomial coefficients directly, including all powers
        # above the leading term to check that equality away from zero
        # must not be assumed.
        powers = [sum(pow(a, j, p) for a in range(p)) for j in range(4 * p)]
        tensors = []
        for n in range(3 * p - 2):
            top = p - 1 + n
            coeff = [(-comb(top, j) * powers[j]) % p for j in range(top + 1)]
            assert not any(coeff[:p-1])
            tensors.append(coeff)
        assert any(any(c[p:]) for c in tensors)
        for a, b, c in product(range(p), repeat=3):
            coeff = tensors[a + b + c]
            assert coeff[p - 1] == int((a + b + c) % p == 0)
            # Evaluate the three simple factors separately at all scalars.
            for t in range(p):
                direct = -sum(pow(1 + j*t, p - 1 + a, p) *
                              pow(1 + j*t, b, p) *
                              pow(1 + j*t, c, p) for j in range(p))
                via_poly = sum(v * pow(t, k, p) for k, v in enumerate(coeff))
                assert (via_poly - direct) % p == 0
            total += 1
    return total


def test_screen():
    count = 0
    for p, dim, rows in ((2, 3, 2), (3, 2, 2), (5, 2, 1)):
        space = list(product(range(p), repeat=dim))
        mats = list(product(space, repeat=rows))
        # Number of matrices accepting each syndrome. The same matrix must
        # be used for all positions of the table.
        accepts = [[int(all(sum(a*b for a, b in zip(row, x)) % p == 0
                            for row in mat)) for x in space] for mat in mats]
        assert all(row[0] == 1 for row in accepts)
        for i in range(1, len(space)):
            assert sum(row[i] for row in accepts) * p**rows == len(mats)
        for i, j, k in combinations(range(1, len(space)), 3):
            errors = (i, i, j, j, j, k)
            scores = [sum(row[l] for l in errors) for row in accepts]
            assert min(scores) * p**rows <= len(errors)
            assert sum(scores) * p**rows == len(errors) * len(mats)
            count += 1
    return count


def test_entropy():
    count = dependent = 0
    for f, bad, n in (((0, 1, 2, 3), (), 2),
                      ((0, 1, 2, 2), (3,), 2),
                      ((0, 1, 0, 0), (2, 3), 2),
                      ((0, 1, 0), (2,), 2),
                      ((0, 1), (), 3)):
        m = len(f)
        u = max(Counter(f[x] for x in range(m) if x not in bad).values())
        v = max(u, len(bad))
        b = len(bad)
        words = list(product(range(m), repeat=n))
        projection = [tuple(f[x] for x in w) for w in words]
        for z in range((len(words)+1)//2, len(words)+1):
            scale = z*m
            exponent = 2*n*b*z
            lhs = (2*z)**scale * (2*u)**(n*scale) * v**exponent
            rhs = m**(n*scale) * u**exponent
            for keep in combinations(range(len(words)), z):
                obs = Counter(projection[i] for i in keep)
                # Multiply the natural-log inequality by z*m then exponentiate.
                assert lhs >= rhs * prod(t**(m*t) for t in obs.values())
                if n == 2:
                    x0 = sum(words[i][0] == 0 for i in keep)
                    y0 = sum(words[i][1] == 0 for i in keep)
                    dependent += (int(0 in keep) * z != x0 * y0)
                count += 1
    return count, dependent


def evaluate(coeff, x, p):
    return sum(a * pow(x, i, p) for i, a in enumerate(coeff)) % p


def code(p, d):
    assert d <= p and d % 2 == 0
    return {tuple(evaluate(coeff, i, p) for i in range(d))
            for coeff in product(range(p), repeat=d//2)}


def proj(w, cut):
    return tuple(w[i] for i in cut)


def test_shortening():
    rng = Random(29936)
    cases = lost = 0
    p, d = 7, 6
    C = code(p, d)
    for cut in combinations(range(d), d//2):
        assert len({proj(w, cut) for w in C}) == p**(d//2)
    for length in (2, 4):
        block_count = (d - length)//2
        for retain in combinations(range(d), length):
            missing = sorted(set(range(d)) - set(retain))
            for pin in combinations(missing, block_count):
                groups = defaultdict(list)
                for w in C:
                    groups[proj(w, pin)].append(w)
                assert len(groups) == p**block_count
                for ws in groups.values():
                    assert len(ws) == p**(length//2)
                    for split in combinations(retain, length//2):
                        assert len({proj(w, split) for w in ws}) == len(ws)
                for _ in range(4):
                    good = {w for w in sorted(C) if rng.randrange(4)}
                    bad = set()
                    while len(bad) < 200:
                        w = tuple(rng.randrange(p) for _ in range(d))
                        if w not in C:
                            bad.add(w)
                    g = Counter(proj(w, pin) for w in good)
                    b = Counter(proj(w, pin) for w in bad)
                    i = max(groups, key=lambda a: 2*len(bad)*g[a] - len(good)*b[a])
                    assert 2 * len(groups) * g[i] >= len(good)
                    assert len(good)*b[i] <= 2*len(bad)*g[i]
                    surviving = {proj(w, retain) for w in good if proj(w, pin) == i}
                    assert len(surviving) == g[i]
                    extra = {proj(w, retain) for w in bad if proj(w, pin) == i}
                    assert len(extra - surviving) <= b[i]
                    # Terms in a fiber are distinct monomials in the erased
                    # variables. A substitution of all ones need not work.
                    x = groups[i][0]
                    j = next(j for j in missing if j not in pin)
                    y = tuple((z + int(t == j)) % p for t, z in enumerate(x))
                    assert y not in C and proj(y, retain) == proj(x, retain)
                    assert proj(y, pin) == i and x[j] != y[j]
                    # Coefficients +1 and -1 cancel at ones but not here.
                    fiber = {x: 1, y: -1}
                    def specialize(weights):
                        return sum(val * weights[w[j]] for w, val in fiber.items())
                    assert specialize([1] * p) == 0
                    assert specialize([int(z == x[j]) for z in range(p)]) == 1
                    lost += 1
                    cases += 1
    return cases, lost


def test_pinning():
    count = 0
    for size in range(1, 5):
        for g in product(range(4), repeat=size):
            for b in product(range(4), repeat=size):
                assert any(sum(g) <= 2*size*x and sum(g)*y <= 2*sum(b)*x
                           for x, y in zip(g, b))
                count += 1
    return count


if __name__ == "__main__":
    print("prime-field mask triples", test_deformation())
    print("repeated-syndrome lists", test_screen())
    print("survivor sets and dependent first cells", *test_entropy())
    print("pinning profiles", test_pinning())
    print("shortenings and unsafe all-ones controls", *test_shortening())

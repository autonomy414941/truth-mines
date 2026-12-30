"""Finite verification of the tree counterexample. No dependencies."""

from itertools import permutations, product
from random import Random


def square(a):
    z = [0] * (2 * len(a) - 1)
    for i, v in enumerate(a):
        for j, u in enumerate(a):
            z[i+j] += v*u
    return z


def polynomials(h):
    a, d = [0, 1], [1, 0]
    for _ in range(h):
        a, d = square([x+y for x, y in zip(a, d)]), square(a)
    return a, d


def check_big():
    a, d = polynomials(10)
    # Second implementation, with no convolution and no coefficient carries.
    x, y = 1 << 2048, 1
    for _ in range(10):
        x, y = (x+y)**2, x*x
    assert sum(a)+sum(d) < 2**2048
    for val, coeff in [(x, a), (y, d)]:
        bs = val.to_bytes(256*len(coeff), "little")
        assert [int.from_bytes(bs[256*i:256*(i+1)], "little")
                for i in range(len(coeff))] == coeff
    c = a[721]
    assert c**16 > 2**23151
    assert c**16 < 2**23152
    # Each chunk uses 64 bottom blocks, losing a factor of two.
    exponent = 64*1442 + 4*23151 - 1
    assert exponent * 1000 > (2886*64 + 1) * 1001
    assert 3491 * 100 < 2886 * 121
    # Hamming volume, using the radius N/100000.
    assert 17 * 2**17 + 2*121000 < 20 * 2**17
    print("Packed coefficients agree", len(a)+len(d))
    print("Bits in the 16th power, chunk exponent", (c**16).bit_length(), exponent)


def bit(x, i):
    return (x >> i) & 1


def sign(x):
    return (-1)**(x % 2)


def select(p, v):
    # Heap order, with vertices 1 through 2L-1.
    return bit(p, v-1)


def legal(p, L):
    return all(select(p, v) or select(p, v//2) for v in range(2, 2*L))


def check_patterns():
    total = 0
    for h in range(4):
        L = 1 << h
        a, d = [0]*(L+1), [0]*(L+1)
        for p in range(1 << (2*L-1)):
            total += 1
            if legal(p, L):
                (a if select(p, 1) else d)[(p >> (L-1)).bit_count()] += 1
        assert (a, d) == polynomials(h)
    print("Markings", total)


def leaf_value(y, a, b):
    return (1 ^ ((a & y).bit_count() % 2)) * (1 ^ ((b & y).bit_count() % 2))


def sample_signs(m, rows):
    """Evaluate all assignments to the wires, including inconsistent ones."""
    L = len(rows)//2
    n, s = 2*m+1, m+2*L
    hist = [0]*(1 << s)
    for y in range(1 << m):
        leaf = sum(leaf_value(y, a, b) << i for i, (a, b)
                   in enumerate(zip(rows[::2], rows[1::2])))
        for t in range(1 << (2*L-1)):
            inner = sum((select(t, 2*v) & select(t, 2*v+1)) << (v-1) for v in range(1, L))
            bad = t ^ (leaf << (L-1)) ^ inner
            for x in range(1 << n):
                base = y ^ sum((bit(x, 2*i) & bit(x, 2*i+1)) << i for i in range(m))
                head = bit(x, n-1) & (t.bit_count() % 2)
                for w in [0, 1]:
                    residual = base | (bad << m) | ((w ^ head) << (s-1))
                    hist[residual] += sign(w)
    # Each coefficient is a literal signed sum over the residual bins.
    return [sum(sign((a & r).bit_count()) * v for r, v in enumerate(hist)) for a in range(1 << s)]


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            b = x.bit_length()
            if b in pivots:
                x ^= pivots[b]
            else:
                pivots[b] = x
                break
    return len(pivots)


def check_literal():
    cases = [(1, [1, 1]), (2, [1, 2]), (2, [1, 2, 3, 1]),
             (3, [1, 2, 4, 7]), (2, [1, 2, 2, 3, 1, 3, 1, 2])]
    count = 0
    for m, rows in cases:
        L = len(rows)//2
        coeff = sample_signs(m, rows)
        # Only the masks with the top gate and the tree root selected.
        assert not any(coeff[:len(coeff)//2])
        for p in range(1, 1 << (2*L-1), 2):
            picked = [j for j in range(L) if select(p, L+j)]
            active = [rows[z] for j in picked for z in (2*j, 2*j+1)]
            nz = 0
            for a in range(1 << m):
                count += 1
                mask = (len(coeff)//2) | (p << m) | a
                val = coeff[mask]
                if not legal(p, L):
                    assert val == 0
                    continue
                tree = prod_pairs(p, L)
                final = sum(sign((a & y).bit_count() + sum(
                    leaf_value(y, rows[2*j], rows[2*j+1]) for j in picked)) for y in range(1 << m))
                assert val == 4 * 2**(2*m-a.bit_count()) * tree * final
                if val:
                    nz += 1
            if legal(p, L) and rank(active) == len(active):
                assert nz == 1 << len(active)
    print("Masks with both top bits, literal signed sums", count)


def prod_pairs(p, L):
    v = 1
    for j in range(1, L):
        a, b = 1-select(p, 2*j), 1-select(p, 2*j+1)
        v *= 2*sign(a*b) if select(p, j) else 4*int(a == b == 0)
    return v


def pulled(m, rows):
    # A^T J A as binary rows. Adjacent rows of A form the pairs.
    return [sum((sum(bit(a, i)*bit(b, j) + bit(b, i)*bit(a, j)
                     for a, b in zip(rows[::2], rows[1::2])) % 2) << j
                for j in range(m)) for i in range(m)]


def restricted(q, basis):
    def pairing(a, b):
        return sum(((r & b).bit_count() % 2)*bit(a, i) for i, r in enumerate(q)) % 2

    return [sum(pairing(a, b) << j for j, b in enumerate(basis)) for a in basis]


def check_forms():
    R = Random(129)
    counts = checks = 0
    for m, pairs in [(1, 1), (2, 2), (3, 2), (4, 2)]:
        for rows in product(range(1 << m), repeat=2*pairs):
            counts += 1
            q = pulled(m, rows)
            r = rank(q)
            assert r >= 2*rank(rows)-2*pairs
            assert r % 2 == 0
            for _ in range(2):
                vectors = [R.randrange(1 << m) for _ in range(R.randrange(m+1))]
                assert rank(restricted(q, vectors)) + 2*(m-rank(vectors)) >= r
                checks += 1
    print("Pair maps and restrictions", counts, checks)


def actual(m, rows, y):
    layer = [leaf_value(y, a, b) for a, b in zip(rows[::2], rows[1::2])]
    values = layer.copy()
    while len(layer) > 1:
        layer = [a*b for a, b in zip(layer[::2], layer[1::2])]
        values.extend(layer)
    return values


def check_realized():
    num = 0
    for m, choices in [(3, permutations(range(1, 8), 4))]:
        for rows in choices:
            if rank(rows) < m:
                continue
            vals = [actual(m, rows, y) for y in range(1 << m)]
            extra = [sum(v[j] << y for y, v in enumerate(vals)) for j in range(3)]
            base = [sum(bit(y, j) << y for y in range(1 << m)) for j in range(m)]
            base.append((1 << (1 << m))-1)
            assert rank(base+extra) == len(base+extra)
            assert sum(sum(v) for v in vals) % 2 == 1
            # The two top child indicators belong to different lines.
            assert all(a != b for a, b in zip(rows[::2], rows[1::2]))
            num += 1
    print("Realized independent gate lists of four distinct forms", num)


def check_small_counterexample():
    # A repeated leaf makes two active contributions cancel in the
    # polar form. Full survival needs the row independence hypothesis.
    rows = [1, 2, 1, 2]
    terms = sample_signs(2, rows)
    root_and_leaves = 7 << 2
    values = terms[len(terms)//2+root_and_leaves:]
    assert sum(v != 0 for v in values) == 1
    assert rank(pulled(2, rows)) == 0
    print("Repeated pair, nonzero shifts out of four", sum(v != 0 for v in values))


if __name__ == "__main__":
    check_big()
    check_patterns()
    check_literal()
    check_realized()
    check_forms()
    check_small_counterexample()

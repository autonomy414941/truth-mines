"""Exact terminal-decoder checks with four unfiltered incoming shares.

The raw vertex consists of an open one-qubit witness, a normalized
five-qubit unitary Choi tensor and four unfiltered incoming legs.  One
internal Bell pair joins the witness to the decoder's retained input.
The four incoming legs can each attach to a transmission Choi tensor
through an edge filter. No edge term is needed for the lower bound.
"""

from fractions import Fraction as F
from itertools import product


def pauli(x, z, v):
    """X^x Z^z in real coordinates. Global phases are immaterial."""
    return [(-1)**((i & z).bit_count()) * v[i] for i in
            (j ^ x for j in range(len(v)))]


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def tensor():
    generators = []
    zero = [1] + [0]*31
    for word in ("XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"):
        x = sum((s == "X") << i for i, s in enumerate(word))
        z = sum((s == "Z") << i for i, s in enumerate(word))
        generators.append((x, z))
        g = pauli(x, z, zero)
        zero = [a+b for a, b in zip(zero, g, strict=True)]
    cols = [zero, pauli(31, 0, zero)]
    assert dot(*cols) == 0 and dot(zero, zero) == 16
    for g in generators:
        for v in cols:
            assert pauli(*g, v) == v
    errors = [(0, 0)] + [(x << i, z << i) for i in range(5)
                         for x, z in ((1, 0), (0, 1), (1, 1))]
    def syndrome(x, z):
        return sum((((x & b) ^ (z & a)).bit_count() & 1) << i
                   for i, (a, b) in enumerate(generators))
    by_syndrome = {syndrome(*p): p for p in errors}
    assert len(by_syndrome) == 16
    # Rows of the real reversible decoder in units of 1/4.
    U = [pauli(*by_syndrome[s], cols[y]) for s in range(16) for y in range(2)]
    assert all(dot(u, v) == 16*(i == j)
               for i, u in enumerate(U) for j, v in enumerate(U))
    for e, y in product(errors, range(2)):
        word = pauli(*e, cols[y])
        result = [dot(row, word) for row in U]
        assert result == [16*(j == 2*syndrome(*e)+y) for j in range(32)]
    return U, generators


def pair_rows(U, generators, own):
    """The cleaned logical X acts on received qubits only."""
    bit = 1 << own
    x, z = next(g for g in generators if g[0] & bit)
    x ^= 31
    assert ((x | z) & bit) == 0
    for j, row in enumerate(U):
        transformed = pauli(x, z, row)
        sign = dot(transformed, U[j ^ 1])
        assert abs(sign) == 16
        assert transformed == [(sign//16)*u for u in U[j ^ 1]]
    # Check the partial Gram matrix for every syndrome and own input pair.
    for j in range(0, 32, 2):
        for a, b in product((0, bit), repeat=2):
            masses = [sum(U[j+y][x | a]*U[j+y][x | b]
                          for x in range(32) if not x & bit) for y in (0, 1)]
            assert masses[0] == masses[1]


def contraction(U, own, x, z, a, b, y):
    """Exact matrix element on an internal Bell outcome (x,z) and report y.

    The two basis witnesses are a and b. The Bell contraction plugs
    a xor x or b xor x into the retained decoder input. All other
    incoming inputs stay open. The denominator is 32 * 16 * 2, from
    Choi normalization, decoder entries and the Bell coefficient.
    """
    bit = 1 << own
    value = sum(U[j][p | ((a ^ x) << own)] * U[j][p | ((b ^ x) << own)]
                for j in range(y, 32, 2) for p in range(32) if not p & bit)
    return F((-1)**(z*(a+b)) * value, 1024)


def dressed(U, own):
    entries = 0
    for a, b in product(range(2), repeat=2):
        c = {(x, z, y): contraction(U, own, x, z, a, b, y)
             for x, z, y in product(range(2), repeat=3)}
        assert sum(c.values()) == (a == b)
        assert c[0, 0, 0] == c[0, 0, 1] == F(a == b, 8)
        for r, bias in product((F(1, 4096), F(1, 3), F(1), F(5), F(32)),
                               (F(1), F(4, 3), F(7), F(128))):
            grams = [sum(c[x, z, y]*r**(2*int(x != 0 or z != 0))*bias**(2*y)
                         for x, z in product(range(2), repeat=2)) for y in range(2)]
            assert grams[0] == (1+3*r*r)*F(a == b, 8)
            assert grams[1] == grams[0]*bias**2
            if a == b:
                p = grams[1]/sum(grams)
                # The two-dimensional principal-angle block for H_v+2O has
                # trace 3 and determinant 2p. Subtracting I/4 keeps it positive.
                assert p >= F(1, 2)
                assert 2*p - F(3, 4) + F(1, 16) > 0
            entries += 1
    return entries


def threshold_pairs():
    count = 0
    for size in range(1, 65):
        for threshold in range((size+1)//2):
            assert 2*threshold < size
            for n in range(size+1):
                if n <= threshold:
                    assert size-n > threshold and size-n >= n
                count += 1
    return count


def erased_slices(U, generators):
    """Identity and neighbor tests, including every off-diagonal matrix element."""
    count = 0
    for held in range(32):
        h = held.bit_count()
        if h not in (1, 2):
            continue
        left = [n for n in range(32) if n & held == n]
        right = [n for n in range(32) if not n & held]
        # Clean a representative of logical X off all held inputs.
        group = [(31, 0)]
        for p, q in generators:
            group += [(x ^ p, z ^ q) for x, z in group]
        x, z = next((x, z) for x, z in group if not (x | z) & held)
        for j in range(32):
            assert abs(dot(pauli(x, z, U[j]), U[j ^ 1])) == 16
        for s, a, b, u, v in product(range(16), range(2), range(2), left, left):
            gram = sum(U[2*s+a][u | k] * U[2*s+b][v | k] for k in right)
            assert gram == (16 >> h)*(u == v)*(a == b)
            count += 1
    return count


def filtered(col, pairs, r):
    """(P + r(I-P)) on a whole group, P the product of Bell projectors."""
    result = {k: r*h for k, h in col.items()}
    for k, h in col.items():
        if any(k[i] != k[j] for i, j in pairs):
            continue
        delta = (1-r)*h / 2**len(pairs)
        for outcome in product(range(2), repeat=len(pairs)):
            word = list(k)
            for (i, j), a in zip(pairs, outcome, strict=True):
                word[i] = word[j] = a
            key = tuple(word)
            result[key] = result.get(key, F(0)) + delta
    return {k: v for k, v in result.items() if v}


def inner(x, y, flag=None):
    return sum((a * y.get(k, 0) for k, a in x.items()
                if flag is None or (k[0] & 1) == flag), F(0))


def edge_columns(U):
    """Full 14-qubit raw kernel, all represented columns.

    Key (y,x,h0,h1,w,r,l,t) consists of five decoder outputs y, three
    untested inputs x, two other decoder inputs h0,h1, an arbitrary
    witness w, the Choi pair r,l of the tested link and a zero t.
    The local group is (w,h0). The edge group is (t,l) and (r,h1).
    """
    base = []
    for w in range(2):
        col = {}
        for y, x, a, b, r in product(range(32), range(8), range(2), range(2), range(2)):
            value = U[y][a | (b << 1) | (x << 2)]
            if value:
                col[y, x, a, b, w, r, r, 0] = F(value)
        base.append(col)
    assert all(inner(base[a], base[b]) == 1024*(a == b)
               for a, b in product(range(2), repeat=2))
    local, edge = ((4, 2),), ((7, 6), (5, 3))
    for rv, re, a in ((F(1, 16), F(1, 512), F(1)), (F(13), F(1, 8), F(1)),
                      (F(2, 3), F(5), F(7, 3)), (F(1, 8), F(11), F(17))):
        dressed = []
        for col in base:
            f = filtered(filtered(col, local, rv), edge, re)
            assert f == filtered(filtered(col, edge, re), local, rv)
            g = {k: h*a**(k[0] & 1) for k, h in f.items()}
            # Inverse sandwich returns precisely the two raw columns.
            x = {k: h/a**(k[0] & 1) for k, h in g.items()}
            assert filtered(filtered(x, edge, 1/re), local, 1/rv) == col
            dressed.append(g)
        M = [[inner(x, y) for y in dressed] for x in dressed]
        assert M[0][0]*M[1][1] > M[0][1]**2
        for x, y in product(dressed, repeat=2):
            assert inner(x, y, 0)*(1+a*a) == inner(x, y)
    print("14-qubit edge, both open-witness columns, 4 pairs of independent scales")


def many_words():
    from math import comb
    for s in (1, 2, 3, 8, 16, 32, 64, 128, 256, 1024):
        a = F(3, 2)
        assert (1+a*a)**s >= 2**s
        # At fixed syndrome the erased transition matrices tensor,
        # so the weight table is the only remaining dependence.
        k = s//4
        fair = sum(F(comb(s, j), 2**s) for j in range(k+1))
        tilted = sum(comb(s, j)*a**(2*j) for j in range(k+1))/(1+a*a)**s
        assert tilted <= fair
        assert fair**4 <= F(16, 27)**s  # exact Chernoff bound for 1/4
    print("OR and threshold checks through 1,024 reports per site")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    U, g = tensor()
    entries = 0
    for own in range(5):
        pair_rows(U, g, own)
        entries += dressed(U, own)
    print("All 16 syndromes, 5 retained share choices, 160 decoder row pairs")
    print(f"{entries} dressed Gram entries, {threshold_pairs()} threshold comparisons")
    print("Vertex plus twice the output projector strictly exceeds I/4")
    print(erased_slices(U, g), "inverse-decoder erasure matrix elements")
    edge_columns(U)
    many_words()


if __name__ == "__main__":
    main()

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


if __name__ == "__main__":
    main()

"""Small exact tests for the distributed readout argument.

All calculations use integers or rational numbers.  There are three players.
Each holds two flag qubits and one output record.  Input qubits can be kept
separately as encoded spectator blocks.  This example isolates the spectral
mechanism and does not simulate an HDX compiler.
"""

from fractions import Fraction as F
from itertools import combinations, product

N = 6
FLAGS = range(1 << N)
ROWS = (0b001111, 0b111100, 0b110011)
RHS = (0, 0, 1)
ZERO = F(0)
ONE = F(1)


def parity(x):
    return x.bit_count() & 1


def record(x):
    return sum((parity(x & a) ^ b) << i for i, (a, b) in enumerate(zip(ROWS, RHS)))


def dot(u, v):
    return sum((a * b for a, b in zip(u, v, strict=True)), ZERO)


def flag_vector(x, delta):
    return [(-1) ** parity(f & x) * delta ** f.bit_count() for f in FLAGS]


def reject(i, y, delta, v):
    """Rank-one rejection on each complementary pair of flag labels."""
    out = [ZERO] * len(FLAGS)
    row = ROWS[i]
    sign = (-1) ** (RHS[i] ^ ((y >> i) & 1))
    for f in FLAGS:
        g = f ^ row
        if g > f:
            weight = (f & row).bit_count()
            u, w = delta**weight, sign * delta ** (4 - weight)
            coeff = (w * v[f] - u * v[g]) / (u * u + w * w)
            out[f], out[g] = w * coeff, -u * coeff
    return out


def basis(f):
    return [F(j == f) for j in FLAGS]


def det(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1) ** i * value * det([r[:i] + r[i + 1:] for r in a[1:]])
               for i, value in enumerate(a[0]) if value)


def positive_definite(a):
    """Sylvester criterion, with exact fractions."""
    return all(det([r[:k] for r in a[:k]]) > 0 for k in range(1, len(a) + 1))


def check_rows():
    assert all(r.bit_count() == 4 for r in ROWS)
    assert all(sum((r >> j) & 1 for r in ROWS) == 2 for j in range(N))
    reports = {record(x) for x in FLAGS}
    assert reports == {1, 2, 4, 7}
    assert min(y.bit_count() for y in reports) == 1
    for s in range(1 << 3):
        witness = next((x for x in FLAGS if not (s & record(x))), None)
        assert (witness is not None) == (s.bit_count() <= 2)
    # In the invertible flag basis every exact kernel is coordinate.
    # For every x and reported y the six checks cost at least one violation.
    assert min((y ^ record(x)).bit_count() + y.bit_count()
               for x, y in product(FLAGS, range(8))) == 1


def check_parent(delta):
    for x in FLAGS:
        v = flag_vector(x, delta)
        assert dot(v, v) == (1 + delta**2)**6
        for i in range(3):
            assert not any(reject(i, record(x), delta, v))
    # Columns, exact symmetry and idempotence.  Row i depends only on y_i.
    for i, yi in product(range(3), (0, 1)):
        y = yi << i
        cols = [reject(i, y, delta, basis(f)) for f in FLAGS]
        assert all(reject(i, y, delta, col) == col for col in cols)
        assert all(cols[f][g] == cols[g][f] for f in FLAGS for g in FLAGS)
        assert sum(cols[f][f] for f in FLAGS) == 32
    v = basis(0)
    def compose(i, j):
        return reject(i, 0, delta, reject(j, 0, delta, v))
    assert (compose(0, 1) != compose(1, 0)) == (delta != 1)
    term_cost = delta**8 / (1 + delta**8)
    for i in range(3):
        assert dot(v, reject(i, 0, delta, v)) == term_cost
    assert term_cost <= (1 + delta**2)**4 - 1
    return term_cost / 2


def check_spectrum(delta, upper):
    # The 512-dimensional target splits into 8 record sectors with 16 orbits
    # of size four in each.  An exact positive lower bound for all blocks
    # rules out zero energy, even for coherent superpositions of assignments.
    cosets = sorted({tuple(sorted((f, *(f ^ row for row in ROWS)))) for f in FLAGS})
    assert len(cosets) == 16 and len(set().union(*cosets)) == 64
    bound = min(upper / 8, F(1, 12))
    blocks = 0
    for y in range(8):
        for orbit in cosets:
            block = []
            for f in orbit:
                v = basis(f)
                terms = [reject(i, y, delta, v) for i in range(3)]
                row = [(sum(t[g] for t in terms) + y.bit_count() * v[g]) / 6
                       - bound * v[g] for g in FLAGS]
                assert all(z == 0 for j, z in enumerate(row) if j not in orbit)
                block.append([row[g] for g in orbit])
            assert positive_definite(block)
            blocks += 1
    assert blocks == 128
    return bound


def five_qubit_code():
    # Stabilizer projection of |00000>, without normalizing scalar 1/4.
    v = [1] + [0] * 31
    for word in ("XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"):
        xm = sum((letter == "X") << i for i, letter in enumerate(word))
        zm = sum((letter == "Z") << i for i, letter in enumerate(word))
        assert not (xm & zm)
        v = [a + (-1) ** parity(i & zm) * v[i ^ xm] for i, a in enumerate(v)]
    return v, [v[31 ^ i] for i in range(32)]


def check_erasure():
    code = five_qubit_code()
    assert dot(code[0], code[1]) == 0 and dot(code[0], code[0]) == dot(code[1], code[1]) == 16
    cases = 0
    for i, j in combinations(range(5), 2):
        mask = (1 << i) | (1 << j)
        values = [0, 1 << i, 1 << j, mask]
        for a, b, u, v in product((0, 1), (0, 1), values, values):
            trace = sum(code[a][k | u] * code[b][k | v] for k in range(32) if not (k & mask))
            assert trace == 4 * (a == b) * (u == v)
            cases += 1
    return cases


def check_noisy_mass():
    cases = 0
    for gamma in (F(0), F(1, 19), F(1, 2), F(3, 4)):
        for r in range(8):
            weights = [gamma ** (y ^ r).bit_count() *
                       (1 - gamma) ** (3 - (y ^ r).bit_count()) for y in range(8)]
            assert sum(weights) == 1
            for s in range(8):
                p = sum(t for y, t in enumerate(weights) if not (y & s))
                assert p == gamma ** (r & s).bit_count() * (1 - gamma) ** (s & ~r).bit_count()
                assert p >= min(gamma, 1 - gamma) ** s.bit_count()
                cases += 1
    return cases


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_rows()
    print("4-XOR energy 1/3, exact violated weight 1/6, every two rows satisfiable")
    print("Erasure matrix entries checked", check_erasure())
    print("Conditional output masses checked", check_noisy_mass())
    for delta in (F(1), F(1, 2), F(1, 3), F(1, 8)):
        upper = check_parent(delta)
        lower = check_spectrum(delta, upper)
        print(f"delta={delta}, 512-dimensional physical target, {lower} < minimum <= {upper}")


if __name__ == "__main__":
    main()

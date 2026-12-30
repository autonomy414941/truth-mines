"""Exact models for noisy coherent readout and the sharp rejection-odds bound.

Every quantity is an integer or fraction. The five blocks of the code
are treated by tensoring their two-share matrix elements. No array of
length 2**25 is needed. The last calculation attains the universal cap.
"""

from fractions import Fraction as F
from itertools import combinations, product


def dot(u, v):
    return sum((a * b for a, b in zip(u, v, strict=True)), F(0))


def times(A, v):
    return [dot(row, v) for row in A]


def reject(v):
    """Project onto the orthogonal complement of the given real vector."""
    norm = dot(v, v)
    return [[F(i == j) - a*b/norm for j, b in enumerate(v)] for i, a in enumerate(v)]


def check_projector(A):
    assert A == [list(row) for row in zip(*A, strict=True)]
    assert all(times(A, row) == row for row in A)


def code_marginals():
    """Both logical bits, in integer units of 1/4, from the four stabilizers."""
    a = [1] + [0]*31
    for g in ("XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"):
        x = sum((s == "X") << j for j, s in enumerate(g))
        z = sum((s == "Z") << j for j, s in enumerate(g))
        a = [h + (-1)**((j & z).bit_count()) * a[j ^ x] for j, h in enumerate(a)]
    C = (a, a[::-1])
    assert dot(C[0], C[1]) == 0 and dot(C[0], C[0]) == dot(C[1], C[1]) == 16
    for i, j in combinations(range(5), 2):
        mask = (1 << i) | (1 << j)
        forms = (0, 1 << i, 1 << j, mask)
        for s, t, x, y in product(range(2), range(2), forms, forms):
            value = sum(C[s][b | x] * C[t][b | y] for b in range(32) if not b & mask)
            assert value == 4 * (s == t) * (x == y)
    # The two checked players read one physical share each of block zero.
    # All other blocks contribute their ordinary (uninspected) Gram matrix.
    gram = {}
    for k, l, u, v in product(range(32), range(32), range(4), range(4)):
        t = sum(C[k & 1][b | u] * C[l & 1][b | v] for b in range(32) if not b & 3)
        gram[k, l, u, v] = F(t * (k >> 1 == l >> 1), 16)
        assert gram[k, l, u, v] == F((k == l) * (u == v), 4)
    return gram


def inputs():
    """Read Z first and then X, writing 1 precisely on rejection."""
    A = [[F(0), F(0)], [F(0), F(1)]]
    B = [[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]]
    check_projector(A)
    check_projector(B)
    assert times(A, times(B, [1, 0])) != times(B, times(A, [1, 0]))
    shifted = [[(A[i][j]+B[i][j])/2 - F(i == j, 8) for j in range(2)] for i in range(2)]
    assert shifted[0][0] > 0 and shifted[0][0]*shifted[1][1] > shifted[0][1]**2
    amp = {}
    v = [F(3, 5), F(4, 5)]
    for a, b in product(range(2), repeat=2):
        u = times(A if a else reject([0, 1]), v)
        w = times(B if b else reject([1, 1]), u)
        for z in range(2):
            amp[a + 2*b + 4*z] = w[z]
    assert all(amp.values()) and sum(t*t for t in amp.values()) == 1
    # With flip probability 1/5 the two coin amplitudes multiply to rationals.
    branches = {(i, y): a*F(2**(2-((i & 3) ^ y).bit_count()), 5)
                for i, a in amp.items() for y in range(4)}
    assert sum(t*t for t in branches.values()) == 1
    assert any(t < 0 for t in branches.values())
    return branches


def flip(f, z):
    return int(f == 1 or (f == 2 and z))


def plane(d, a, y, z):
    v = [d**(f != 0) * a**(flip(f, z)*(1-2*y)) for f in range(3)]
    P = reject(v)
    check_projector(P)
    assert times(P, v) == [0, 0, 0]
    # Every orbit's unique accepted line has nonzero rejection probability.
    assert sum(v[f]**2 for f in range(3) if y ^ flip(f, z)) > 0
    return v, P


def measured(d, a, gram, branches):
    """Two sites, with f=1 an X and f=2 a CNOT from a private share."""
    matrices = {(j, y, z): plane(d, a[j], y, z)
                for j, y, z in product(range(2), repeat=3)}
    # For each classical component of the pure state, group the nine flag
    # coefficients by the opposite flag. Check both parents directly.
    tested = 0
    for (i, y), h in branches.items():
        for u in range(4):
            vals = {}
            for f in product(range(3), repeat=2):
                out = y ^ sum(flip(f[j], (u >> j) & 1) << j for j in range(2))
                vals[f] = h * d**sum(t != 0 for t in f) * a[0]**(out & 1) * a[1]**(out >> 1)
            for j in range(2):
                v, P = matrices[j, (y >> j) & 1, (u >> j) & 1]
                for other in range(3):
                    vec = [vals[t, other] if j == 0 else vals[other, t] for t in range(3)]
                    assert times(P, vec) == [0, 0, 0]
                    tested += 1

    total = F(0)
    for j in range(2):
        e = {}
        for y in range(2):
            e[y] = sum(matrices[j, y, z][1][0][0] for z in range(2)) / 2
            assert 0 <= e[y] < 1
        budget = 2*d**2*a[j]**2
        price = 5*budget
        assert e[0] <= price/(1+price)
        odds = F(0)
        for (i, y), h in branches.items():
            bit = (y >> j) & 1
            odds += h*h*a[j]**(2*bit)*e[bit]/(1-e[bit])
        assert odds <= budget
        total += e[0]/4
        for k, l in product(range(32), repeat=2):
            cost = sum(gram[k, l, u, u]*matrices[j, 0, (u >> j) & 1][1][0][0]
                       for u in range(4))
            assert cost == (k == l)*e[0]
    assert total > 0
    print(f"delta={d}, bias={a}, {tested} lines, compression on 32 dimensions = {total}")


def sharp():
    """One true rejecting word and one fault branch, all s reports visible."""
    count = 0
    for s, root, d, a in product((1, 2, 4, 8, 16, 64), (2, 3, 8), (2, 32, 1024), (1, 2, 7)):
        # gamma is 1/root**2. The clean component with record zero and
        # the fault component with record all ones have the same hidden codeword.
        p = F(1, root**(2*s))
        w = F(a**s, d)
        pair = [F(1, root**s), w]
        P = reject(pair)
        check_projector(P)
        assert times(P, pair) == [0, 0]
        assert pair[0]**2 == p
        budget = w*w
        x = budget/p
        e = P[0][0]
        assert 0 < e < 1 and p*e/(1-e) == budget and e == x/(1+x)
        count += 1
    print(f"{count} exact saturations of the rejection odds and the scalar cap")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    gram = code_marginals()
    branches = inputs()
    print("Noncommuting input > I/8, 32 coherent branches,", len(gram), "code entries")
    for d, a in ((F(1), (F(1), F(1))), (F(1, 16), (F(2), F(3))),
                 (F(1, 256), (F(3), F(4)))):
        measured(d, a, gram, branches)
    sharp()


if __name__ == "__main__":
    main()

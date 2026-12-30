"""Exact finite checks for the affine first-moment and trivalent proofs.

Run with Python 3.10 or later. No dependencies. These checks illustrate
small obstructions and modelling conventions. The upper bounds are proved
independently in the accompanying formal development.
"""

from fractions import Fraction as Q
from itertools import product
from random import Random


def incidence(mask, v, n):
    """Rank-one increment, row zero in the low bits."""
    value = 0
    while mask:
        if mask & 1:
            value ^= v
        mask >>= 1
        v <<= n
    return value


def couplings(m, n):
    masks, vectors = range(2**m), range(2**n)
    count = 0
    for u, v in product(masks, vectors):
        delta = incidence(2*u+1, v, n)
        for mask, b in product(range(2**(m+1)), vectors):
            # A translation of the averaging list rotates the column.
            x = incidence(mask, b, n)
            y = incidence(mask ^ (2*u+1), b, n)
            assert delta ^ x ^ y == incidence(2*u+1, v ^ b, n)
            count += 1
        for a, b in product(masks, vectors):
            # A translation of the second list rotates the row mask.
            x = incidence(2*a, b, n)
            y = incidence(2*a, b ^ v, n)
            assert delta ^ x ^ y == incidence(2*(u ^ a)+1, v, n)
            count += 1
    print(f"{m=} {n=} direction identities {count}")


def dist(x, y):
    i, a = x
    j, b = y
    return abs(a-b) if i == j else a+b


def mid(x, y):
    i, a = x
    j, b = y
    if i == j:
        return i, Q(a+b, 2)
    if a == b:
        return 0, Q(0)
    return (i if a > b else j), Q(abs(a-b), 2)


def mean(xs):
    # Pair entries differing in the low bit, then the next bit, etc.
    assert len(xs) and len(xs) & (len(xs)-1) == 0
    while len(xs) > 1:
        xs = [mid(x, y) for x, y in zip(xs[::2], xs[1::2])]
    return xs[0]


def smooth(f, steps):
    return [mean([f[x ^ step] for step in steps]) for x in range(len(f))]


def avg(xs):
    xs = list(xs)
    return Q(sum(xs), len(xs))


def profiles(f, increments):
    return [[dist(x, f[i ^ a]) for i, x in enumerate(f)] for a in increments]


def check_profiles(m, n, trials):
    from_all = range(2**((m+1)*n))
    shape = list(product(range(2**m), range(2**n)))
    affine = [incidence(2*a+1, b, n) for a, b in shape]
    lower = [incidence(2*a, b, n) for a, b in shape]
    full = affine+lower
    rng = Random(1048576*m+n)
    assert len(from_all) <= 64
    for trial in range(trials):
        f = [(rng.randrange(4), Q(rng.randrange(1, 10))) for _ in from_all]
        if trial == 0:
            # Even on a line, simply taking the square root of the
            # comparison factor fails for one or two mask bits.
            f = [(0, Q((i >> n) & 1)) for i in from_all]
        diameter = max(dist(x, y) for x, y in product(f, repeat=2))
        original = profiles(f, affine)
        bill = avg(map(avg, original))
        spread = avg(dist(x, y) for x, y in product(f, repeat=2))
        if trial == 0:
            assert spread == 2*bill > 0
            if m in (1, 2):
                assert spread**2 > (m+1)*bill**2
        assert avg(dist(x, y)**2 for x, y in product(f, repeat=2)) <= (
            (m+1) * avg(avg(v*v for v in row) for row in original))
        g = f
        for t in range(4):
            j = smooth(g, full)
            h = smooth(j, lower)
            assert avg(dist(x, y) for x, y in zip(g, j)) <= 2*bill
            assert avg(dist(x, y) for x, y in zip(j, h)) <= 2*bill
            assert avg(dist(x, y) for x, y in zip(f, h)) <= (2*t+4)*bill
            for row in profiles(h, affine):
                assert avg(row) <= bill
                assert avg(v*v for v in row) <= bill**2 + diameter**2 / 2**t
            g = j
    print(f"{m=} {n=} tree placements {trials}, line ratio 2, four mixing times")


def rotation(x, n):
    return (x >> 1) | ((x & 1) << (n-1))


def cut_trials(n):
    # For a cycle permutation enumerate *all* terminal cuts and minimize
    # exactly over all placements of all other vertices in {0,1}.
    states = range(1 << n)

    def vertical(cost):
        # Min-plus Hamming transform. Each bit may change once at cost 1.
        cost = list(cost)
        for i in range(n):
            cost = [min(v, cost[x ^ (1 << i)]+1) for x, v in enumerate(cost)]
        return cost

    def step(cost):
        # The last vertical edge, and both matchings at the preceding row.
        odd = vertical(cost)
        return [min(odd[y]+(x ^ y).bit_count()+(x ^ rotation(y, n)).bit_count()
                    for y in states) for x in states]

    diagram = [0]*len(states)
    for length in range(1, 4):
        diagram = step(diagram)
        root = vertical(diagram)
        row = []
        for branches in (1, 2):
            total = vertical([branches*c for c in root])
            star = [min(x.bit_count(), n-x.bit_count()) for x in states]
            deficient = sum(need > got for need, got in zip(star, total))
            row.append(deficient)
            if n == 8 and length == 1 and branches == 1:
                assert total[15] == 2 and star[15] == 4
            if length*branches >= n//4:
                assert deficient == 0
            assert total[1] == 1
        print(f"{n=} {length=} deficient cuts among {1 << n} for one/two branches {row}")


def windows():
    rng = Random(31415)
    checks = 0
    for i in list(range(9, 51))+[63, 64, 100, 250]:
        z = 2**i
        m = z**16 - 1
        assert 1 <= m < 2**(64*(i//3))
        a, b = 2**(64*(i-1)), 2**(64*i)
        for k in [a+1, a+m, b-1, b, rng.randrange(a+1, b)]:
            n, rem = divmod(k, m+1)
            ell = k-n-m
            assert 1 <= n <= a and 0 <= ell <= m*n
            assert m*n-ell == m-rem
            assert z**56 <= k
            assert 256*(m+1)**2 == 2**(8+32*i)
            for s, t in [(1, 1), (z**3//8, z), (rng.randrange(1, z**3//8),
                                                rng.randrange(1, z+1))]:
                r = z**3//(4*s)+1
                w = r*s+t
                assert 0 < w <= z**3 and w*z*z <= (z*z+4)*r*s
                assert (1+Q(10, z*z))*(2-Q(2, z)) <= 2-Q(1, z)
                checks += 1
    print("Window, projection and rounding checks", checks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires assertions.")
    for m, n in [(1, 1), (1, 2), (2, 1), (2, 2)]:
        couplings(m, n)
        check_profiles(m, n, 8)
    for n in (4, 8):
        cut_trials(n)
    windows()

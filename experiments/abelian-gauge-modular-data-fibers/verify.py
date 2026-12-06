"""Exact finite-field controls for the modular-data fiber proofs."""
from itertools import combinations, product
from math import gcd, lcm


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def sum9(x, y):
    return (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)


def neg9(x):
    return (-x) % 3 + 3 * ((-(x // 3)) % 3)


def mul9(x, y):
    a, b = x % 3, x // 3
    c, d = y % 3, y // 3
    return (a*c - b*d) % 3 + 3 * ((a*d + b*c) % 3)


def cube9(x):
    return mul9(mul9(x, x), x)


def trace9(x):
    return sum9(x, cube9(x))


def determinant(a, b, c, indices):
    i, j, k = indices
    return (a[i]*(b[j]*c[k] - b[k]*c[j])
            + a[j]*(b[k]*c[i] - b[i]*c[k])
            + a[k]*(b[i]*c[j] - b[j]*c[i])) % 3


def pivot_insert(pivots, row):
    for i in sorted(pivots):
        if row[i]:
            scale = row[i]
            row = [(x - scale*y) % 3 for x, y in zip(row, pivots[i])]
    for i, entry in enumerate(row):
        if entry:
            pivots[i] = [(entry*x) % 3 for x in row]
            break


def spread_test():
    """Solve the support constraints on all twenty independent 3-form entries."""
    basis = [tuple(int(i == j) for j in range(6)) for i in range(6)]
    indices = list(combinations(range(6), 3))
    pivots = {}
    for a in product(range(3), repeat=6):
        # Multiply by a root of X^2 + 1 over F3, using the pairs (0,1),(2,3),(4,5).
        ia = tuple((-a[i+1]) % 3 if i % 2 == 0 else a[i-1] for i in range(6))
        for c in basis:
            pivot_insert(pivots, [determinant(a, ia, c, ijk) for ijk in indices])
    require(len(pivots) == 18, "annihilator dimension")

    def volume_coordinate(triple):
        blocks = tuple(i // 2 for i in triple)
        if len(set(blocks)) < 3:
            return 0
        value = 1
        for i in triple:
            value = mul9(value, 3 if i % 2 else 1)
        return value  # Increasing indices put distinct blocks in positive order.

    forms = set()
    probe_words = set()
    for u in range(9):
        h = tuple(trace9(mul9(u, volume_coordinate(triple))) for triple in indices)
        require(all(sum(x*y for x, y in zip(row, h)) % 3 == 0
                    for row in pivots.values()), "trace volume outside solution space")
        forms.add(h)
        if u:
            probe_words.add((trace9(u), trace9(mul9(3, u))))
    require(len(forms) == 3**(20-len(pivots)) and len(probe_words) == 8, "exhaustion")
    wrong = [0] * 20
    wrong[indices.index((0, 1, 2))] = 1
    require(any(sum(x*y for x, y in zip(row, wrong)) % 3 for row in pivots.values()),
            "outside form should fail line-incidence equations")

    orbits = {frozenset((u, neg9(u), cube9(u), neg9(cube9(u)))) for u in range(1, 9)}
    require(sorted(map(len, orbits)) == [2, 2, 4], "semilinear orbits")
    require(len({frozenset((u, neg9(u))) for u in range(1, 9)}) == 4,
            "omitting Frobenius should overcount")
    require(sum(1 for u in range(9) if trace9(u) == 0) == 3, "trace alone has a kernel")
    print("F9 incidence equations: rank 18/20; all 9 forms, 8 nonzero probe words, 3 orbits")


def polar_test():
    """Raw type-III cocycle in exponent three, including independent central phases."""
    vectors = list(product(range(3), repeat=3))

    def multiplier(a, x, y):
        return (x[0]*a[1]*y[2] - a[0]*x[1]*y[2] - x[0]*y[1]*a[2]) % 3

    def phase(a, x):
        return (2*(multiplier(x, a, a) - multiplier(a, x, x))) % 3

    n = 0
    nonsymmetric = False
    nonzero_radical_phase = False
    for a in vectors:
        for x in vectors:
            require((phase(a, x) + phase(x, a)) % 3 == 0, "Hopf phase cancellation")
            require(phase(a, a) == 0, "diagonal cancellation")
            for y in vectors:
                total = tuple((i + j) % 3 for i, j in zip(x, y))
                delta = phase(a, x) + phase(a, y) - phase(a, total)
                left, right = multiplier(a, x, y), multiplier(a, y, x)
                require((2*delta - left - right) % 3 == 0, "symmetric multiplier")
                require((right-left-determinant(a, x, y, (0, 1, 2))) % 3 == 0,
                        "commutator alternation")
                nonsymmetric |= left != right
                n += 1
            if x == tuple((-i) % 3 for i in a) and phase(a, x):
                nonzero_radical_phase = True
    require(nonsymmetric and nonzero_radical_phase, "trilinear perturbation must act nontrivially")
    print(f"F3 polar identities: {n} triples; nontrivial multipliers and radical phases detected")


def cyclic_kernel_test():
    """Evaluate cyclic sums of type-III cocycles at unequal invariant factors."""
    triples = ((2, 2, 2), (2, 2, 4), (2, 4, 4), (4, 4, 4), (4, 4, 8),
               (3, 3, 3), (3, 9, 9))
    cases = 0
    for ni, nj, nk in triples:
        survivors = set(range(ni))
        for a, b, c in product(range(ni), range(nj), range(nk)):
            order = lcm(ni//gcd(ni, a), nj//gcd(nj, b), nk//gcd(nk, c))
            raw = sum(-a*((j*b) % nj)*c for j in range(order))
            survivors = {h for h in survivors if (raw*h) % ni == 0}
            cases += 1
        expected = set(range(0, ni, 2)) if ni == nj == nk and ni % 2 == 0 else set(range(ni))
        require(survivors == expected, "exact elementary divisor kernel")
    print(f"Cyclic restriction kernel: {cases} fluxes on {len(triples)} groups")


def fano_test():
    """Enumerate the cyclic restriction orbits using all binary bases."""
    permutations = []
    for a, b, c in product(range(1, 8), repeat=3):
        images = [0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c]
        if len(set(images)) == 8:
            permutations.append(images)
    require(len(permutations) == 168, "binary linear group order")
    odd_support = {mask for mask in range(0, 256, 2) if mask.bit_count() % 2}
    orbit_sizes = []
    while odd_support:
        mask = min(odd_support)
        orbit = {sum(1 << g[i] for i in range(8) if mask & (1 << i))
                 for g in permutations}
        require(orbit <= odd_support, "orbits partition the cubic restriction functions")
        odd_support -= orbit
        orbit_sizes.append(len(orbit))
    require(sorted(orbit_sizes) == [1, 7, 7, 21, 28], "Fano support orbit sizes")
    line = (1 << 1) | (1 << 2) | (1 << 3)
    basis = (1 << 1) | (1 << 2) | (1 << 4)
    require(all(sum(1 << g[i] for i in (1, 2, 3)) != basis for g in permutations)
            and line.bit_count() == basis.bit_count(), "support cardinality loses the line orbit")
    print("Rank 22: 64 cubic functions in 5 orbits; equal-weight control separated")


def minimum_odd_rank_test():
    """Enumerate pairs of a Gram matrix and a nonzero volume coefficient."""
    for p in (3, 5):
        # A state stores the three diagonal entries, then entries 12, 13, 23,
        # then the volume. The primitive scalar 2 generates both unit groups.
        unseen = {gram + (u,) for gram in product(range(p), repeat=6) for u in range(1, p)}
        fiber_sizes = {}
        while unseen:
            seed = unseen.pop()
            todo = [seed]
            least_gram = seed[:6]
            while todo:
                a, b, c, d, e, f, u = todo.pop()
                least_gram = min(least_gram, (a, b, c, d, e, f))
                # Basis changes: cycle, swap 1 and 2, add 2 to 1, double 1.
                images = ((b, c, a, f, d, e, u),
                          (b, a, c, d, f, e, -u % p),
                          ((a + 2*d + b) % p, b, c, (d + b) % p, (e + f) % p, f, u),
                          (4*a % p, b, c, 2*d % p, 2*e % p, f, 2*u % p))
                for image in images:
                    if image in unseen:
                        unseen.remove(image)
                        todo.append(image)
            fiber_sizes[least_gram] = 1 + fiber_sizes.get(least_gram, 0)
        expected = sorted([1]*5 + [(p-1)//2]*2)
        require(sorted(fiber_sizes.values()) == expected, "minimal odd-rank fibers")
        if p == 5:
            require(max(fiber_sizes.values()) > 1, "forgetting the volume merges classes")
        print(f"F{p} minimal rank: seven data, fiber sizes {expected}")


def borromean_braid_test():
    """Compare the two braids on the meridians of a three-punctured disk."""
    def inverse(word):
        return tuple(-x for x in reversed(word))

    def reduced(word):
        result = []
        for letter in word:
            if result and result[-1] == -letter:
                result.pop()
            else:
                result.append(letter)
        return tuple(result)

    def images(braid):
        meridians = [(1,), (2,), (3,)]
        for crossing in braid:
            i = abs(crossing) - 1
            a, b = meridians[i:i + 2]
            if crossing > 0:
                meridians[i:i + 2] = [reduced(a + b + inverse(a)), a]
            else:
                meridians[i:i + 2] = [b, reduced(inverse(b) + a + b)]
        return meridians

    commutator = (1, 1, 2, 2, -1, -1, -2, -2)
    standard = (1, -2) * 3
    require(images(commutator) == images(standard), "oriented Borromean braid")
    require(images(inverse(commutator)) != images(standard), "orientation control")
    mirror = tuple(-x for x in commutator)
    conjugator = (1, 1, 2, 2)
    require(images(mirror) == images(inverse(conjugator) + commutator + conjugator),
            "the mirror is conjugate by a pure braid")
    print("Borromean braid: meridians and mirror conjugacy agree; inverse distinguished")


if __name__ == "__main__":
    borromean_braid_test()
    fano_test()
    minimum_odd_rank_test()
    cyclic_kernel_test()
    spread_test()
    polar_test()

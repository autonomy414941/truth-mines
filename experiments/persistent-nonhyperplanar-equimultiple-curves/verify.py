"""Exact finite checks for the Hasse jets and the intermediate-ring quotient."""

from heapq import heappop, heappush
from itertools import product
from math import comb, gcd, prod


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def normal_form(value, degrees, weights):
    coefficients = tuple(
        (value * pow(weight, -1, degree)) % degree
        for degree, weight in zip(degrees, weights)
    )
    block, remainder = divmod(
        value - sum(a * u for a, u in zip(weights, coefficients)), prod(degrees)
    )
    require(remainder == 0, "residue normal form did not recover the weight")
    return block, coefficients


def jet_tests(prime, degrees):
    dimension = len(degrees)
    common = prod(degrees)
    weights = tuple(common // degree for degree in degrees)
    gap = (dimension - 1) * common - sum(weights)
    require(normal_form(gap, degrees, weights)[0] == -1, "Frobenius gap")
    terms = []
    for residues in product(range(prime), repeat=dimension):
        numerator = sum(r * a for r, a in zip(residues, weights))
        if not numerator or numerator % prime:
            continue
        smaller = numerator // prime
        require(normal_form(smaller, degrees, weights)[0] < 0, "small gap")
        carry, base = normal_form(gap - smaller, degrees, weights)
        require(carry >= 0, "reflected semigroup element")
        lifted = [r + prime * u for r, u in zip(residues, base)]
        lifted[0] += prime * carry * degrees[0]
        require(sum(lifted) > prime, "pure tangent equation")
        require(sum(a * u for a, u in zip(weights, lifted)) == prime * gap,
                "weighted degree")
        terms.append(tuple(lifted))

    require(len(terms) == prime ** (dimension - 1) - 1, "residue support")
    count = 0
    for alpha in product(range(prime), repeat=dimension):
        if sum(alpha) >= prime:
            continue
        value = -sum(prod(comb(u, r) for u, r in zip(term, alpha)) for term in terms)
        require(value % prime == int(not any(alpha)), "full Taylor coefficient")
        count += 1
    require((-len(terms) + 1) % prime != 1, "omitting a summand changes the value")
    return count


def two_factor_minima(anchor, tails):
    """Minimum exponent in each anchor residue in the square of the tail ideal."""
    best = [None] * anchor
    queue = []

    def improve(value):
        residue = value % anchor
        if best[residue] is None or value < best[residue]:
            best[residue] = value
            heappush(queue, value)

    for a in tails:
        for b in tails:
            improve(a + b)
    while queue:
        value = heappop(queue)
        if best[value % anchor] == value:
            for addend in tails:
                improve(value + addend)
    require(None not in best, "primitive curve")
    return best


def delay_tests(anchor, weights, length):
    scale = 1 + anchor * ((2 * max(weights) + 2) * (length + 1) // anchor + 1)
    require(gcd(scale, anchor) == 1, "primitive stretch")
    old = tuple(scale * value for value in weights)
    count = 0
    for stage in range(length + 1):
        tails = [value - stage * anchor for value in old]
        minima = two_factor_minima(anchor, tails)
        require(minima[0] > anchor, "surviving anchor")
        for leaf in old:
            require(leaf < minima[leaf % anchor], "surviving original leaf")
            count += 1
    return count


def directional_controls():
    # Hasse polar coefficients of pure initial forms of order n.
    count = 0
    for p in (2, 3, 5, 7):
        for n in range(2, 32):
            linear = comb(n, n - 1) % p
            require(bool(linear) == bool(n % p), "coprime polar")
            # Mixed initial form X^(n-1)Y always has a linear polar.
            require(comb(n - 1, n - 1) % p == 1, "mixed polar")
            count += 1
    # In dimension two the low-order moment on a residue line need not vanish.
    for p in (2, 3, 5):
        require(sum(pow(x, p - 1, p) for x in range(p)) % p != 0,
                "line support must fail at order p-1")
    # After sixteen point blowups (4,65,78,91) acquires the parameter t.
    require(two_factor_minima(4, (1, 14, 27))[65 % 4] <= 65,
            "loss of an original socle direction beyond the delay")
    return count


def main():
    jets = sum(jet_tests(p, degrees) for p, degrees in (
        (2, (7, 11, 13)), (3, (11, 13, 17)), (5, (17, 19, 23)),
        (2, (11, 13, 17, 19)), (3, (13, 17, 19, 23)),
    ))
    tails = sum(delay_tests(m, v, length) for m, v, length in (
        (7, (15, 19, 32), 12), (5, (6, 7, 8, 9), 9),
        (77, (91, 143, 1691), 4),
    ))
    print(f"Taylor coefficients {jets}, surviving tails {tails}, polar controls "
          f"{directional_controls()}: PASS")


if __name__ == "__main__":
    main()

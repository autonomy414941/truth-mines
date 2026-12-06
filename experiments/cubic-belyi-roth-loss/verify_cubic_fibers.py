"""Replay the low-degree enumeration, exact binary identities and local obstructions."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import gcd, isqrt


def require(condition, message):
    if not condition:
        raise ValueError(message)


def partitions(n):
    return [
        part
        for size in range(1, n + 1)
        for part in combinations_with_replacement(range(1, n + 1), size)
        if sum(part) == n
    ]


def fiber_types(n, outside_ramification):
    allowed = partitions(n)
    return {
        (mark, left, right)
        for mark in allowed
        if any(mark.count(e) >= 3 for e in mark)
        for left, right in combinations_with_replacement(allowed, 2)
        if len(mark) + len(left) + len(right) == n + 2 + outside_ramification
    }


def verify_passports():
    for degree in range(1, 6):
        expected = set()
        if degree >= 3:
            expected.add(((1,) * degree, (degree,), (degree,)))
        if degree == 5:
            for k in (1, 2):
                expected.add(((1, 1, 1, 2), (5,), (k, 5 - k)))
        require(fiber_types(degree, 0) == expected, "low-degree passports")
    quartic = ((1, 1, 1, 1), (4,), (1, 3))
    require(quartic in fiber_types(4, 1) and quartic not in fiber_types(4, 0),
            "extra ramification makes a spurious quartic candidate")


def resultant(left, right):
    """Sylvester determinant, eliminated exactly over Q, leading coefficient first."""
    m, n = len(left) - 1, len(right) - 1
    rows = []
    for coefficients, count in ((left, n), (right, m)):
        for shift in range(count):
            rows.append([Fraction(0)] * shift + list(map(Fraction, coefficients))
                        + [Fraction(0)] * (count - 1 - shift))
    determinant = Fraction(1)
    for i in range(len(rows)):
        pivot = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            rows[i], rows[pivot] = rows[pivot], rows[i]
            determinant *= -1
        row = rows[i]
        determinant *= row[i]
        for j in range(i + 1, len(rows)):
            ratio = rows[j][i] / row[i]
            rows[j] = [a - ratio * b for a, b in zip(rows[j], row)]
    return determinant


def cubic(coeff, x, y=1):
    a, b, c, d = coeff
    return a*x**3 + b*x*x*y + c*x*y*y + d*y**3


def discriminant(coeff):
    a, b, c, _ = coeff
    return -resultant(coeff, (3*a, 2*b, c)) / a


EXCEPTIONAL = (1, -18, 113, -256)
PURE = (1, -11, 27, 27)
SHIFTED = (1, 0, 5, -10)


def jvalue(z):
    return 4*(z*z-z+1)**3 / (27*z*z*(z-1)**2)


def verify_identities():
    # More rational inputs than the degree certify each cleared polynomial identity.
    for z in map(Fraction, range(-8, 10)):
        first = z*(5-z)**4 - 256
        second = 108 - z*z*(5-z)**3
        require(first == (z-1)**2*cubic(EXCEPTIONAL, z), "first quintic")
        require(second == (z-2)**2*cubic(PURE, z), "second quintic")
        require((6-z)*(z-1)**4 == 256-(z-5)**2*(z**3+5*z+10),
                "elliptic database map after taking the quotient")
        require(cubic(EXCEPTIONAL, z+6) == cubic(SHIFTED, z), "shift")
        require(27*cubic(PURE, z) == 4*(2*z-9)**3 - 5*(z-9)**3, "pure field")
        require(4*(z*z-z+1)**3 - 27*z*z*(z-1)**2 == ((z+1)*(2*z-1)*(z-2))**2,
                "sextic branch fiber")
        if z not in (0, 1):
            require(jvalue(z) == jvalue(1-z) == jvalue(1/z), "sextic descent")
    require(cubic(EXCEPTIONAL, 1) != 0 and cubic(PURE, 2) != 0,
            "critical multiplicities are exactly two")
    require(discriminant(EXCEPTIONAL) == -2*40**2, "exceptional discriminant")
    require(discriminant(PURE) == -3*60**2, "pure discriminant")
    for coeff, prime in ((EXCEPTIONAL, 3), (PURE, 7)):
        require(all(cubic(coeff, x) % prime for x in range(prime)), "irreducible cubic")
    a, b, c, d = PURE

    def hessian(x, y=1):
        return (b*b-3*a*c)*x*x + (b*c-9*a*d)*x*y + (c*c-3*b*d)*y*y

    pair = (Fraction(9, 2), Fraction(9))
    require(all(hessian(x) == 0 for x in pair), "rational power-map pair")
    require(all(hessian(x) != 0 for x in (0, 2, 5)), "disjoint finite extra marks")
    require(hessian(1, 0) != 0, "the quintic pole is outside the Hessian pair")


def radical(n):
    require(n != 0, "radical needs a nonzero argument")
    n = abs(n)
    d = 2
    out = 1
    while d*d <= n:
        if n % d == 0:
            out *= d
            while n % d == 0:
                n //= d
        d += 1
    return out*n


def verify_primitive_triples():
    require(2*9*4*8*32 == 18432, "exceptional constant")
    full_gcd_seen = False
    for q in range(1, 22):
        for h in range(3*q+1):
            if gcd(h, q) != 1:
                continue
            u = h+6*q
            a = u*(5*q-u)**4
            c = 256*q**5
            b = c-a
            g = gcd(a, c)
            full_gcd_seen |= g == 256
            require(256 % g == 0 and c//g >= q**5, "primitive height")
            require(-b == (u-q)**2*cubic(SHIFTED, h, q), "homogeneous small factor")
            actual = radical(a//g)*radical(b//g)*radical(c//g)
            require(actual <= 2*abs(u*(5*q-u)*(u-q)*cubic(SHIFTED, h, q))*radical(q),
                    "denominator radical retained")
    require(full_gcd_seen, "failure control for assuming primitive evaluations")
    # Common integer divisors cannot be canceled out of a radical by homogeneity.
    a, b, c = 54, 10, 64
    g = gcd(a, c)
    require(radical((a//g)*(b//g)*(c//g))*g**3 != radical(a*b*c),
            "incorrect radical scaling escaped detection")


def short_mark_at_root(coeff, p, s):
    bound = isqrt(p)
    residues = {}
    for i, j in product(range(bound+1), repeat=2):
        residue = (i-s*j) % p
        if residue in residues:
            a, b = residues[residue]
            u, v = i-a, j-b
            common = gcd(u, v)
            u, v = u//common, v//common
            require(v != 0 and cubic(coeff, u, v) % p == 0, "primitive collision")
            require(max(abs(u), abs(v))**2 <= p, "height-square bound")
            return
        residues[residue] = (i, j)
    raise ValueError("pigeonhole witness missing")


def verify_collisions():
    primes = [p for p in range(5, 106) if all(p % k for k in range(2, isqrt(p)+1))]
    count = 0
    for coeff in (SHIFTED, PURE, (1, 0, -3, 1), (1, -1, 0, -1)):
        disc = discriminant(coeff)
        for p in primes:
            if disc % p == 0:
                continue
            for s in range(p):
                if cubic(coeff, s) % p == 0:
                    short_mark_at_root(coeff, p, s)
                    count += 1
    require(count > 50, "collision coverage")
    # At a discriminant prime the fourth mark can lie on a degree-three cover.
    p = 11
    bad = (1, -3*p, 3*p*p, -3*p**3)
    require(cubic(bad, p) % p == 0 and discriminant(bad) % p == 0,
            "excluded collision prime")
    for z in range(7):
        require(cubic(bad, z) == (z-p)**3-2*p**3, "degree-three counterexample")
    for p in primes:
        image = Fraction(1, 1-p)
        at_mark = image / (image-1)
        require(at_mark == Fraction(1, p) and
                p**p*at_mark*(1-at_mark)**(p-1) == (p-1)**(p-1),
                "degree-3p upper construction")
    return count


def verify_fixed_divisors():
    # This primitive irreducible cubic has fixed divisor two.
    even_form = (2, 1, 1, 4)
    require(all(cubic(even_form, x) % 3 for x in range(3)), "irreducible even form")
    require(all(cubic(even_form, x, y) % 2 == 0 for x, y in product(range(2), repeat=2))
            and cubic(even_form, 1, 0) == 2, "fixed divisor cannot be ignored")
    require(cubic(even_form, 2, 1) == 2*13, "prime after normalizing by two")
    forms = [((1, 0, 0, 2), 1), (even_form, 2)]
    for form, e in forms:
        disc = discriminant(form)
        prime_values = set()
        for a, b in product(range(1, 26), repeat=2):
            if max(a, b) > 2*min(a, b):
                continue
            value = cubic(form, e*a, b)
            prime = value // e
            if prime < 5 or any(prime % i == 0 for i in range(2, isqrt(prime)+1)):
                continue
            if disc % prime == 0:
                continue
            height = max(e*a, b)
            require(value == e*prime and gcd(e*a, b) == 1, "primitive pole at a prime value")
            require(16*e**4*prime >= cubic(form, e, 1)*height**3,
                    "prime value of cubic size in the sample cone")
            require(prime <= sum(map(abs, form))*height**3, "single-prime ceiling")
            prime_values.add(prime)
        require(len(prime_values) >= 10, "insufficient prime-value controls")

    # The six target permutations can cost a factor of two in height.
    value = Fraction(-5, 4)
    permutations = (value, 1-value, 1/value, 1/(1-value),
                    value/(value-1), (value-1)/value)
    interior = [w for w in permutations if 0 < w < 1]
    old_height = max(abs(value.numerator), value.denominator)
    require(len(interior) == 2 and
            all(old_height < w.denominator <= 2*old_height for w in interior),
            "permuting the target can increase the required denominator")


def main():
    verify_passports()
    verify_identities()
    verify_primitive_triples()
    verify_fixed_divisors()
    count = verify_collisions()
    print(f"PASS: cubic passports, branch identities, prime-value boxes, primitive radicals, "
          f"{count} modular collision witnesses and negative controls")


if __name__ == "__main__":
    main()

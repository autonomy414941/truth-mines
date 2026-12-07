"""Compare finite Euler products, CRT inclusion-exclusion and full-period counts."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd, lcm, prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(maxsize=None)
def units(modulus):
    return tuple(n for n in range(modulus) if gcd(n, modulus) == 1)


def subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def bad(n, prime, family):
    return any(coefficient * (n**4 + shift) % prime**2 == 0
               for coefficient, shift in family)


def local_failure(q, a, prime, family):
    common = gcd(q, prime**2)
    count = sum(bad(n, prime, family) for n in units(prime**2)
                if (n - a) % common == 0)
    return Fraction(count * len(units(common)), len(units(prime**2)))


def compare_fibers(q, family):
    primes = (2, 3, 5)
    modulus = lcm(q, prod(primes)**2)
    counts = Counter(n % q for n in units(modulus)
                     if all(not bad(n, p, family) for p in primes))

    # Independently form every inclusion-exclusion term at its own period.
    signed = Counter()
    for wanted in subsets(primes):
        d = prod(wanted)
        period = lcm(q, d**2)
        residues = Counter(n % q for n in units(period)
                           if all(bad(n, p, family) for p in wanted))
        sign = (-1)**len(wanted)
        for a, number in residues.items():
            signed[a] += Fraction(sign * number, len(units(period)))
    for a in units(q):
        finite_product = prod(1 - local_failure(q, a, p, family) for p in primes)
        actual = Fraction(counts[a], len(units(modulus)))
        require(actual == signed[a] == finite_product / len(units(q)),
                f"local density mismatch for q={q}, a={a}, family={family}")
    return len(units(q))


def check_divisor_truncation():
    primes = (2, 3, 5, 7, 11)
    for bad_primes in subsets(primes):
        radical = prod(bad_primes)
        divisors = [(prod(s), (-1)**len(s)) for s in subsets(bad_primes)]
        for cutoff in range(2, 50):
            partial = sum(sign for d, sign in divisors if d <= cutoff)
            if partial != int(radical == 1):
                require(radical > cutoff, "exact support below cutoff")
                require(any(p > cutoff for p in bad_primes)
                        or any(cutoff < d <= cutoff**2 for d, _ in divisors),
                        "missing divisor crossing")
    for factors in [(), (2,), (2, 3), (2, 3, 5)]:
        divisors = [prod(s) for s in subsets(factors)]
        count = sum(lcm(*choices) == prod(factors) for choices in product(divisors, repeat=4))
        require(count == 15**len(factors), "fourth moment lcm multiplicity")


def main():
    families = [((1, 2),), ((1, 3),), ((1, 2), (1, 11), (1, 19)),
                ((1, 19), (1, 19)), ((5, 2),), ((4, 1),)]
    moduli = (1, 2, 3, 4, 7, 8, 9, 12, 18, 25, 27, 35, 45)
    count = sum(compare_fibers(q, family) for family in families for q in moduli)
    check_divisor_truncation()

    # Each alternative below gives an explicitly different prediction.
    odd_obstruction = ((1, 3),)
    integer_failure = Fraction(sum(bad(n, 2, odd_obstruction) for n in range(4)), 4)
    require(local_failure(1, 0, 2, odd_obstruction) == 1 != integer_failure,
            "all-integer normalization survived")
    partly_bad = ((1, 2),)
    root = next(n for n in units(9) if bad(n, 3, partly_bad))
    require(local_failure(9, root, 3, partly_bad) == 1
            and local_failure(1, 0, 3, partly_bad) == Fraction(1, 3),
            "ignoring the progression fiber survived")
    overlap = ((1, 2), (1, 11))
    require(local_failure(1, 0, 3, overlap)
            != sum(local_failure(1, 0, 3, (f,)) for f in overlap),
            "summing repeated local roots survived")
    partial = sum((-1)**len(s) for s in subsets((2, 3)) if prod(s) <= 3)
    require(partial == -1 and max(2, 3) <= 3,
            "a tail test based only on single primes survived")
    print(f"PASS: {count} reduced fibers, three exact counts for each; "
          "divisor crossing and fourth moment; 4 counterexamples")


if __name__ == "__main__":
    main()

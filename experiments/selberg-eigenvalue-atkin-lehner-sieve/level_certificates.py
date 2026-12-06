"""Certify levels: no exceptional newform in any sign and parity class of a squarefree level."""
from fractions import Fraction
from itertools import product as cartesian

import positivity_certificate
from class_trace import TraceEngine, product

DELTA = Fraction(1, 4)


def prime_factors(n):
    """Prime factors of a squarefree n, increasing."""
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            n //= p
            if n % p == 0:
                raise ValueError("level is not squarefree")
        else:
            p += 1
    if n > 1:
        out.append(n)
    return tuple(out)


def classes(level_primes):
    """All (signs, parity) classes of a level."""
    for parity in (0, 1):
        for signs in cartesian((1, -1), repeat=len(level_primes)):
            yield dict(zip(level_primes, signs)), parity


def certify_level(engine, level, size, sieve=True, keep_constant=False):
    """Certificates for all classes of the level with test functions supported in [-2 size delta, 2 size delta].

    Returns a list of (signs, parity, result) with result from positivity_certificate.certify.
    """
    level_primes = prime_factors(level)
    mcount = 2 * size - 1
    if mcount > engine.count:
        raise ValueError("engine basis is too small")
    cosets = engine.coset_vectors(level_primes, mcount, sieve)
    out = []
    for eps, parity in classes(level_primes):
        vector = engine.class_vector(level_primes, eps, parity, mcount, cosets, sieve, keep_constant)
        result = positivity_certificate.certify(vector, size, engine.basis.delta)
        out.append((tuple(eps[p] for p in level_primes), parity, result))
    return out


def certify_divisors(engine, top, sizes, default_size):
    """Certify every class of every level dividing top.

    sizes maps a level to the number of hat functions to use; the other levels use
    default_size.  Returns [(level, number of classes, size, largest bound)] and raises
    RuntimeError when a class has no certificate.
    """
    rows = []
    for level in range(1, top + 1):
        if top % level:
            continue
        size = sizes.get(level, default_size)
        results = certify_level(engine, level, size)
        bound, ok = worst_bound(results)
        if not ok:
            raise RuntimeError("level %d: no certificate (bound %s)" % (level, bound))
        if len(results) != 2 ** (len(prime_factors(level)) + 1):
            raise RuntimeError("level %d: wrong number of classes" % level)
        rows.append((level, len(results), size, bound))
    return rows


def worst_bound(results):
    """(largest bound, all certified) over the classes of a level."""
    bounds = [r["bound"] for _, _, r in results]
    if any(b is None for b in bounds):
        return None, False
    return max(bounds), all(r["certified"] for _, _, r in results)


def new_density(level):
    """Density of newforms per class: prod (p - 1) / (24 * 2^omega)."""
    primes = prime_factors(level)
    return Fraction(product(p - 1 for p in primes), 24 * 2 ** len(primes))

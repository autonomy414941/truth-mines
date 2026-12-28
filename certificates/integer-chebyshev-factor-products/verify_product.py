"""Certify the supremum of an explicit integer factor product on [0, 1/4]."""

import hashlib
import json
from pathlib import Path


BITS = 58
UNIT = 1 << BITS
GRID = 2048
BLOCK_BITS = 8
PRECISION = 105


def logarithm_table():
    """Integer lower and upper bounds for UNIT * log(j / GRID)."""
    lower, upper = [0], [0]
    for j in range(GRID, 2 * GRID):
        denominator = 60 * j**6
        fifth = 60*j**5 - 30*j**4 + 20*j**3 - 15*j**2 + 12*j
        lower.append(lower[-1] + (fifth - 10) * UNIT // denominator)
        upper.append(upper[-1] - (-(fifth * UNIT) // denominator))
    return lower, upper


LOWER, UPPER = logarithm_table()


def log_integer(n, upper):
    """One-sided natural logarithm of a positive integer, scaled by UNIT."""
    if n <= 0:
        raise ValueError("logarithm requires a positive integer")
    k = n.bit_length() - 1
    j = (n * GRID) >> k
    denominator = j << k
    s = ((n * GRID - denominator) << BITS) // denominator
    if upper:
        correction = s + 1 - s*s*(3*GRID - 2) // (6*GRID*UNIT)
        return k*UPPER[-1] + UPPER[j - GRID] + correction
    correction = s - ((s + 1)**2 + 2*UNIT - 1) // (2*UNIT)
    return k*LOWER[-1] + LOWER[j - GRID] + correction


def block_models(factors, block):
    """Enclose each polynomial in the local coordinate y in [-1,1]."""
    center = 2*block + 1
    power = BLOCK_BITS + 3
    entries = []
    for exponent, polynomial in factors:
        degree = len(polynomial) - 1
        coeff = [polynomial[0]]
        for j, term in enumerate(polynomial[1:], 1):
            coeff = (
                [center*coeff[0] + (term << (j*power))]
                + [center*b + a for a, b in zip(coeff, coeff[1:])]
                + [coeff[-1]]
            )
        cut = max(abs(a).bit_length() for a in coeff) - PRECISION
        if cut > 0:
            coeff = [(a + (1 << (cut - 1))) >> cut for a in coeff]
        else:
            coeff = [a << (-cut) for a in coeff]
        scale = cut - degree*power
        log_scale = scale * (UPPER[-1] if scale >= 0 else LOWER[-1])
        curvature = sum((abs(a) + 1)*j*(j - 1)//2 for j, a in enumerate(coeff))
        while len(coeff) > 1 and coeff[-1] == 0:
            coeff.pop()
        derivative = [j*a for j, a in enumerate(coeff) if j]
        entries.append((exponent, coeff[::-1], derivative[::-1], 2*(degree + 1),
                        (degree + 2)**2, curvature, log_scale))
    return entries


def horner(coefficients, numerator, bits):
    value = 0
    for coefficient in coefficients:
        value = ((value * numerator) >> bits) + coefficient
    return value


def ceil_shift(value, bits):
    """Round value / 2**bits toward positive infinity."""
    return -((-value) >> bits)


def log_product_upper(entries, center, depth):
    """Uniform bound on a cell of local center center/2^depth and radius 2^-depth."""
    total = slope = 0
    for e, coeff, derivative, error, slope_error, curvature, log_scale in entries:
        value = horner(coeff, center, depth)
        linear = horner(derivative, center, depth)
        magnitude = abs(value)
        remainder = error + ceil_shift(slope_error, depth) + ceil_shift(curvature, 2*depth)
        change = remainder + ceil_shift(abs(linear), depth)
        if magnitude > change:
            if value < 0:
                linear = -linear
            slope += e * ((linear << BITS) // (magnitude << depth))
            upper = log_integer(magnitude, True) + 1 - (-(remainder << BITS) // magnitude)
        else:
            upper = log_integer(magnitude + change, True)
        total += e * (upper + log_scale)
    return total + abs(slope)


class UncertifiedCell(Exception):
    """The proposed threshold was not certified on this dyadic cell."""


def certify(factors, numerator, denominator):
    if not factors or not 0 < numerator < denominator:
        raise ValueError("expected a factor product and a threshold in (0,1)")
    for exponent, polynomial in factors:
        if type(exponent) is not int or exponent <= 0:
            raise ValueError("exponents must be positive integers")
        if len(polynomial) < 2 or any(type(a) is not int for a in polynomial) or not polynomial[0]:
            raise ValueError("expected a positive-degree integer polynomial in descending order")
    degree = 2 * sum(e*(len(polynomial) - 1) for e, polynomial in factors)
    target = degree * (log_integer(numerator, False) - log_integer(denominator, True))
    leaves = deepest = 0
    for block in range(1 << BLOCK_BITS):
        entries = block_models(factors, block)
        cells = [(0, 0)]
        while cells:
            center, depth = cells.pop()
            if log_product_upper(entries, center, depth) < target:
                leaves += 1
                deepest = max(deepest, depth)
            elif depth >= 40:
                raise UncertifiedCell((block, center, depth))
            else:
                cells.extend(((2*center - 1, depth + 1), (2*center + 1, depth + 1)))
    return degree, leaves, deepest + BLOCK_BITS


def negative_controls():
    # Both products have normalized norm 1/2. The second peaks in the interior.
    for factors in ([(1, [1, 0])], [(1, [-4, 1, 0])]):
        try:
            certify(factors, 49, 100)
        except UncertifiedCell:
            continue
        raise RuntimeError("accepted a threshold below the exact supremum")
    # The same products must pass with a threshold above their exact norm.
    for factors in ([(1, [1, 0])], [(1, [-4, 1, 0])]):
        certify(factors, 51, 100)


LIBRARY_DIGEST = "b01b2ddfd055e4fe532dd347756ae7d35867ffad8daf99b63813093a03b2a48b"
LIBRARY_LOWER = (42264094674, 10**11)
ATOM_BITS = 52


def dyadic_numerator(polynomial, node, bits):
    value = polynomial[0]
    for k, coefficient in enumerate(polynomial[1:], 1):
        value = value*node + (coefficient << (k*bits))
    return value


def factor_mean_exceeds(polynomial, atoms, target):
    """Compare a lower bound on the discrete log mean to its proposed threshold."""
    degree = len(polynomial) - 1
    shift = ATOM_BITS * degree
    lower = 0
    for node, mass in atoms:
        value = dyadic_numerator(polynomial, node, ATOM_BITS)
        if not value:
            return False
        lower += mass * (log_integer(abs(value), False) - shift*UPPER[-1])
    return lower > 2*degree*target


def verify_library(library_path=None):
    path = Path(library_path) if library_path is not None else Path(__file__).with_name("library-obstruction.json")
    data = json.loads(path.read_text(encoding="utf-8"))
    polynomials, atoms = data["polynomials"], data["atoms"]
    canonical = json.dumps(polynomials, separators=(",", ":")).encode("ascii")
    if hashlib.sha256(canonical).hexdigest() != LIBRARY_DIGEST:
        raise ValueError("November polynomial library digest mismatch")
    if not atoms or any(type(n) is not int or type(m) is not int or
                        not 0 <= n <= 1 << (ATOM_BITS - 2) or m <= 0 for n, m in atoms):
        raise ValueError("invalid dyadic atom or integer mass")
    p, q = LIBRARY_LOWER
    target = sum(m for _, m in atoms) * (log_integer(p, True) - log_integer(q, False))
    if factor_mean_exceeds([1 << ATOM_BITS, -atoms[0][0]], atoms, target):
        raise RuntimeError("an atom annihilating a factor must invalidate its log-mean test")
    for polynomial in polynomials:
        if not factor_mean_exceeds(polynomial, atoms, target):
            raise ValueError(f"library separation failed at polynomial {polynomial}")
    print(f"PASS: {len(atoms)} atoms separate all {len(polynomials)} November factors at {p}/{q}.")


def check_point_value(factors, point, threshold):
    """Certify a lower threshold for this particular product's normalized norm."""
    node, bits = point
    if type(bits) is not int or bits < 2 or type(node) is not int or not 0 <= node <= 1 << (bits - 2):
        raise ValueError("point outside the proof interval")
    p, q = threshold
    degree = lower = 0
    for exponent, polynomial in factors:
        d = len(polynomial) - 1
        value = abs(dyadic_numerator(polynomial, node, bits))
        if not value:
            raise ValueError("witness vanishes at the comparison point")
        lower += exponent*(log_integer(value, False) - bits*d*UPPER[-1])
        degree += 2*exponent*d
    if lower <= degree*(log_integer(p, True) - log_integer(q, False)):
        raise ValueError("point does not exclude the proposed smaller threshold")


def main(argv=None):
    import argparse

    parser = argparse.ArgumentParser(description="Verify integer Chebyshev factor product and library obstruction.")
    parser.add_argument("--product", help="path to product.json")
    parser.add_argument("--library", help="path to library-obstruction.json")
    args = parser.parse_args(argv)
    product_path = Path(args.product) if args.product is not None else Path(__file__).with_name("product.json")
    data = json.loads(product_path.read_text(encoding="utf-8"))
    negative_controls()
    verify_library(args.library)
    numerator, denominator = data["upper_bound"]
    if (numerator, denominator) != (42263465, 10**8):
        raise ValueError("threshold differs from the stated theorem")
    if len(data["factors"]) != 236:
        raise ValueError(f"expected 236 factors, got {len(data['factors'])}")
    degree, leaves, depth = certify(data["factors"], numerator, denominator)
    check_point_value(data["factors"], data["point"], data["point_floor"])
    print(f"PASS: {len(data['factors'])} factors, x-degree {degree}, {leaves} dyadic leaves, "
          f"maximum depth {depth}.")
    print(f"t_Z([0,1]) < {numerator}/{denominator}. Point comparison and negative controls passed.")


if __name__ == "__main__":
    main()

"""Compute two local circular-unit depths at 37 in the integral cyclotomic ring."""

from math import comb

PRIME = 37
RAMIFICATION = PRIME - 1
MODULUS = PRIME**3
ONE = (1,) + (0,) * (RAMIFICATION - 1)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def reduce_cyclic(coefficients):
    """Subtract the top coefficient times 1 + X + ... + X^36."""
    top = coefficients[-1]
    return tuple((x - top) % MODULUS for x in coefficients[:-1])


def multiply(left, right):
    product = [0] * PRIME
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            product[(i + j) % PRIME] += a * b
    return reduce_cyclic(product)


def power(value, exponent):
    result = ONE
    while exponent:
        if exponent % 2:
            result = multiply(result, value)
        value = multiply(value, value)
        exponent //= 2
    return result


def projected_unit(character):
    # eta = zeta^18 + zeta^19. Use the idempotent modulo 37^2.
    precision = PRIME**2
    result = ONE
    for a in range(1, PRIME):
        conjugate = [0] * PRIME
        conjugate[(18 * a) % PRIME] += 1
        conjugate[(19 * a) % PRIME] += 1
        teichmuller = pow(a, PRIME, precision)
        exponent = pow(teichmuller, -character, precision) * pow(36, -1, precision)
        result = multiply(result, power(reduce_cyclic(conjugate), exponent % precision))
    return result


def uniformizer_valuation(unit):
    coefficients = list(power(unit, PRIME - 1))
    coefficients[0] -= 1
    # Change the integral basis from zeta to pi=zeta-1. The valuations of
    # nonzero terms b_j*pi^j are distinct modulo the ramification degree.
    values = []
    for j in range(RAMIFICATION):
        b = sum(comb(k, j) * coefficients[k] for k in range(j, RAMIFICATION)) % MODULUS
        if b:
            valuation = j
            while b % PRIME == 0:
                b //= PRIME
                valuation += RAMIFICATION
            values.append(valuation)
    require(values and min(values) < 3 * RAMIFICATION, "valuation exceeds precision")
    return min(values)


def bernoulli_residue(character):
    # Faulhaber at N=p^2, reduced modulo p^5 before dividing by N.
    count = PRIME**2
    modulus = PRIME**5
    exponent = character * PRIME
    total = sum(pow(a, exponent, modulus) for a in range(count)) % modulus
    require(total % count == 0, "normalized power sum must be integral")
    return total // count


def main():
    irregular = uniformizer_valuation(projected_unit(32))
    regular = uniformizer_valuation(projected_unit(2))
    require(irregular == 68, "irregular local valuation")
    require(regular == 2, "regular-character control")
    require(RAMIFICATION + 2 <= irregular < 2 * RAMIFICATION + 2,
            "locally a 37th power with exact depth one")
    require(regular < RAMIFICATION + 2, "regular unit is locally primitive")
    coefficients = [0] * PRIME
    coefficients[18] = coefficients[19] = 1
    eta = reduce_cyclic(coefficients)
    require(uniformizer_valuation(eta) == 2, "unprojected circular unit is primitive locally")
    require(uniformizer_valuation(power(eta, PRIME)) == 38, "37th power has local depth one")
    require(bernoulli_residue(32) == 2 * PRIME**2, "irregular Bernoulli control")
    require(bernoulli_residue(2) == 105 * PRIME, "regular Bernoulli control")
    print("PASS: B_1184 and B_74 modulo 37^3 independently give local depths one and zero.")
    print("PASS: valuations 68 and 2 on character projections, 2 and 38 on eta and eta^37.")


if __name__ == "__main__":
    main()

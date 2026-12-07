"""Certify the projected circular-unit symbols at two primes of Q(zeta_37)."""

from math import isqrt


P = 37
CHARACTER = 32


def require(condition, message):
    if not condition:
        raise ValueError(message)


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def cubic_norm():
    """Compute Res(X^3-X^2-1, Phi_37) by multiplication modulo the cubic."""
    def times_x(poly):
        a, b, c = poly
        return c, a, b + c

    phi = (0, 0, 0)
    power = (1, 0, 0)
    for _ in range(P):
        phi = tuple(a + b for a, b in zip(phi, power))
        power = times_x(power)
    a, b, c = phi
    d, e, f = times_x(phi)
    g, h, i = times_x((d, e, f))
    return a * (e*i - f*h) - b * (d*i - f*g) + c * (d*h - e*g)


def projector(level):
    modulus = P**level
    weights = []
    for a in range(1, P):
        omega = pow(a, P**(level - 1), modulus)
        require(omega % P == a and pow(omega, P - 1, modulus) == 1,
                "invalid Teichmueller lift")
        weights.append(pow((P - 1) * pow(omega, CHARACTER, modulus), -1, modulus))
    return weights


def symbol(q, z, level, weights):
    modulus = P**level
    require((q - 1) % modulus == 0, "insufficient roots of unity in residue field")
    unit = 1
    for a, weight in enumerate(weights, start=1):
        # The real circular unit eta_2 = zeta^18 (1 + zeta).
        conjugate = (pow(z, 18*a, q) + pow(z, 19*a, q)) % q
        unit = unit * pow(conjugate, weight, q) % q
    return pow(unit, (q - 1) // modulus, q)


def check_residue_field(q, z):
    require(is_prime(q), "composite residue characteristic")
    require(1 < z < q and pow(z, P, q) == 1, "expected a primitive 37th root")


def main():
    q, z = 1_385_429, 955_212
    check_residue_field(q, z)
    require(q == 1 + 1012 * P**2, "wrong residue field size")
    require(cubic_norm() == q, "wrong norm for the principal prime")
    require((z**3 - z**2 - 1) % q == 0, "cubic generator outside the prime")
    require(len({pow(2, j, P) for j in range(P - 1)}) == P - 1,
            "2 must generate the Galois group")

    first, second = projector(1), projector(2)
    require([w % P for w in second] == first, "incompatible projectors")
    shallow = symbol(q, z, 1, first)
    deep = symbol(q, z, 2, second)
    require(shallow == 1, "principal witness has nontrivial first symbol")
    require(deep == pow(z, 17, q) == 1_175_369, "incorrect second symbol")
    require(pow(deep, P, q) == shallow, "incompatible symbols")
    character_at_two = pow(2, P * CHARACTER, P**2)
    require(symbol(q, z*z % q, 2, second) == pow(deep, character_at_two, q),
            "incorrect character on the conjugate prime")

    # Reusing level-one integer representatives changes the higher symbol.
    naive = symbol(q, z, 2, first)
    require(naive == 388_357 and naive != deep, "naive lift control")

    control_q, control_z = 149, 16
    check_residue_field(control_q, control_z)
    control = symbol(control_q, control_z, 1, first)
    require(control == pow(control_z, 29, control_q) == 67, "first-symbol control")
    print(f"principal q={q}, z={z}, norm={cubic_norm()}, symbols=({shallow}, {deep})")
    print(f"control q={control_q}, z={control_z}, first symbol={control}")
    print(f"naive lift at q={q}, second symbol={naive}")


if __name__ == "__main__":
    main()

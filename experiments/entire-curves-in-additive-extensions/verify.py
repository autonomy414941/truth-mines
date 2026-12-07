"""Exact local checks for additive torsors, elliptic principal parts and cosets."""

from fractions import Fraction
from math import comb


def check(statement, label):
    if not statement:
        raise ValueError(label)


def multiply(left, right):
    return [
        sum(left[i] * right[n - i] for i in range(n + 1))
        for n in range(len(left))
    ]


def elliptic_parameter(degree):
    # Substituting x=u/t^2, y=-u/t^3 gives u^2-u=t^4 and u(0)=1.
    u = [1]
    for n in range(1, degree + 1):
        u.append(int(n == 4) - sum(u[i] * u[n - i] for i in range(1, n)))
    square = multiply(u, u)
    check(all(square[n] - u[n] == int(n == 4) for n in range(degree + 1)),
          "Weierstrass equation")
    # If dx/(2y)=w dt then 2u(w-1)=-t u'.
    w = [Fraction(1)]
    for n in range(1, degree + 1):
        w.append(-Fraction(n * u[n], 2) -
                 sum(u[i] * w[n - i] for i in range(1, n)))
    return u, w


def check_residues():
    degree = 48
    u, w = elliptic_parameter(degree)
    for n, coefficient in enumerate(w):
        k, remainder = divmod(n, 4)
        expected = 0 if remainder else (-1) ** k * comb(2 * k, k)
        check(coefficient == expected, f"residue of t^(-{n + 1}) omega")
    check(w[0] == 1 and w[1] == 0, "simple and double pole controls")
    check(u[:3] == [1, 0, 0], "principal part of x")
    # Each x^a y^b omega is regular away from O. Its Laurent shift is -2a-3b.
    powers = [[1] + [0] * degree]
    for _ in range(20):
        powers.append(multiply(powers[-1], u))
    count = 0
    for a in range(17):
        for b in range(4):
            pole = 2 * a + 3 * b
            if pole:
                coefficient = (-1) ** b * multiply(powers[a + b], w)[pole - 1]
                check(coefficient == 0, f"residue of x^{a} y^{b} omega")
                count += 1
    return count


def check_chart_changes():
    count = 0
    for a in range(-3, 4):
        for b in range(-3, 4):
            for h in range(-3, 4):
                changed = a + h * b
                check((a == b == 0) == (changed == b == 0), "base locus")
                check((b == 0 and a != 0) == (b == 0 and changed != 0),
                      "infinity locus")
                check(changed - h * b == a, "inverse affine chart change")
                count += 1
    # A rational change with a pole can create poles. At (a,b)=(0,1),
    # adding 1/t gives [1:t], whose specialization lies at infinity.
    def translate_with_simple_pole(a, b, t):
        return t * a + b, t * b

    numerator, denominator = translate_with_simple_pole(0, 1, 0)
    check(numerator != 0 and denominator == 0, "singular chart creates infinity")
    return count


def check_cosets():
    def parabola(t):
        return t, t * t

    def mixed(t):
        return t - 1, t

    # Both curves contain the identity, so a coset would be a subgroup.
    for a in range(1, 7):
        for b in range(1, 7):
            x, y = parabola(a)
            z, w = parabola(b)
            check(parabola(x + z)[1] != y + w, "parabola subgroup control")
            x, y = mixed(a + 1)
            z, w = mixed(b + 1)
            check(mixed(y * w)[0] != x + z, "mixed graph subgroup control")
            check(3 * (a + b) == 3 * a + 3 * b, "linear section control")


if __name__ == "__main__":
    residues = check_residues()
    charts = check_chart_changes()
    check_cosets()
    print(f"PASS: elliptic residue series through degree 48, {residues} "
          f"global forms, {charts} chart changes and 36 coset pairs")

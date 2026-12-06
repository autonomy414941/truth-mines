"""Exact coordinate checks for constructible symmetron algebraization."""

from fractions import Fraction as F
from itertools import combinations, product


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def cubic(center, point):
    a, b, c = center[:3]
    x, y, z = point[:3]
    return ((a - x) * (b * z - y * c) - (c - z) * (a * y - x * b)) / 6


def reflect(center, point):
    coordinates = tuple(2 * a - x for a, x in zip(center, point))
    return coordinates[:3] + (coordinates[3] + cubic(center, point),)


def midpoint(left, right):
    half = tuple((x + y) / 2 for x, y in zip(left, right))
    return half[:3] + (half[3] - cubic(half, left) / 2,)


def check_free_word_coefficients():
    # exp(A) exp(-B) exp(A), truncated after homogeneous degree three.
    # A word's coefficient is obtained by cutting it into three pure runs.
    factorials = (1, 1, 2, 6)

    def exponential_product(word):
        total = F(0)
        for i in range(len(word) + 1):
            for j in range(i, len(word) + 1):
                if word == "A" * i + "B" * (j - i) + "A" * (len(word) - j):
                    total += F((-1) ** (j - i),
                               factorials[i] * factorials[j - i] * factorials[len(word) - j])
        return total

    linear = {"A": 2, "B": -1}
    # [A-B,[A,B]], expanded in the free algebra.
    bracket = {"AAB": 1, "ABA": -2, "BAA": 1,
               "BBA": 1, "BAB": -2, "ABB": 1}
    for length in range(1, 4):
        for letters in product("AB", repeat=length):
            word = "".join(letters)
            # The logarithm is Z-Z^2/2+Z^3/3, where Z has no constant term.
            coeff = exponential_product(word)
            for i in range(1, length):
                coeff -= exponential_product(word[:i]) * exponential_product(word[i:]) / 2
                for j in range(i + 1, length):
                    coeff += (exponential_product(word[:i]) * exponential_product(word[i:j])
                              * exponential_product(word[j:]) / 3)
            check(coeff == linear.get(word, 0) + F(bracket.get(word, 0), 6),
                  "free logarithm coefficient " + word)


def check_polynomial_coordinates():
    # Logarithmic coordinates along E12, E23, E34, E14 in the odd eigenspace.
    points = [tuple(map(F, row)) for row in [
        (0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0),
        (1, 2, 3, 4), (-2, 3, -1, 2), (3, -2, 4, F(1, 9))]]
    a = tuple(map(F, (1, 0, 1, 0)))
    b = tuple(map(F, (0, 1, 0, 0)))
    check(reflect(a, b)[3] == F(-1, 3), "signed cubic witness")
    nonaffine = False
    for a, b in product(points, repeat=2):
        check(reflect(a, a) == a, "idempotence")
        check(reflect(a, reflect(a, b)) == b, "involutivity")
        check(reflect(midpoint(a, b), a) == b, "midpoint reflects")
        check(midpoint(b, reflect(a, b)) == a, "unique center")
        check(midpoint(a, b) == midpoint(b, a), "symmetric midpoint")
        nonaffine |= midpoint(a, b)[3] != (a[3] + b[3]) / 2
    for a, b, c in product(points, repeat=3):
        check(reflect(a, reflect(b, c)) == reflect(reflect(a, b), reflect(a, c)),
              "symmetry conjugacy")
    check(nonaffine, "affine midpoint must fail in this example")
    return len(points)**2, len(points)**3


def check_exceptional_points():
    def swap(x):
        return 1 - x if x in (0, 1) else x

    def transported(a, x):
        return swap(2 * swap(a) - swap(x))

    points = list(map(F, range(-3, 5)))
    for x, y in product(points, repeat=2):
        center = swap((swap(x) + swap(y)) / 2)
        check(transported(center, x) == y, "transported midpoint")
        check(transported(center, y) == x, "transported reverse reflection")
    # Specializing the joint rational law at an exceptional center gives a
    # wrong rational map on a whole dense subset of the second variable.
    check(transported(0, 8) == -6 and 2 * 0 - 8 == -8, "bad specialization")
    check(swap(2 * 0 - 4) != 2 * swap(0) - swap(4), "nongeneric automorphism control")
    return len(points)**2


def check_shortest_words():
    def evaluate(letters):
        a, b = 1, 0
        for s in letters:
            a, b = -a, (b + 2 * a * s) % 5
        return a, b

    count = 0
    for word in product(range(5), repeat=4):
        for i, j in combinations(range(len(word)), 2):
            if word[i] != word[j]:
                continue
            conjugates = tuple((2 * word[i] - s) % 5 for s in word[i + 1:j])
            shorter = word[:i] + conjugates + word[j + 1:]
            check(evaluate(shorter) == evaluate(word), "conjugation shortening")
            count += 1
    check(evaluate((0, 1, 0)) != evaluate((1,)), "plain deletion must fail")
    return count


def check_characteristic():
    # A shear (x,y) -> (x,y+x^p) is nonidentity even though its
    # polynomial Jacobian in characteristic p is identically the identity.
    for p in (2, 3, 5, 7, 11):
        check((1, (0 + 1**p) % p) != (1, 0), "Frobenius shear at (1,0)")
        check(p % p == 0 and F(p, 1) != 0, "formal derivative coefficient")
    # A jet alone cannot fix a disconnected carrier.  On the abelian group
    # Q x Z/3 the genuine automorphism (x,i) -> (x,-i) fixes the first
    # component pointwise and exchanges the other two.
    def neg(i):
        return -i % 3

    for i, j in product(range(3), repeat=2):
        check(neg(2*i-j) == (2*neg(i)-neg(j)) % 3, "component automorphism")
    check(neg(0) == 0 and neg(1) != 1, "one-component marking control")


def main():
    check_free_word_coefficients()
    pairs, triples = check_polynomial_coordinates()
    charts = check_exceptional_points()
    shortened = check_shortest_words()
    check_characteristic()
    print(f"PASS: 14 free-word coefficients, {pairs} polynomial pairs, {triples} conjugacy triples, "
          f"{charts} chart pairs, {shortened} exact word shortenings; controls passed.")


if __name__ == "__main__":
    main()

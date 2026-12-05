"""Exact checks in the free truncated algebra F_5<X,Y> and in UT_6(F_5)."""

from functools import cache
from itertools import combinations, product


P = 5
DEGREE = 6
ONE = {"": 1}
X = {"x": 1}
Y = {"y": 1}
checks = 0


def check(condition, name):
    global checks
    if not condition:
        raise ArithmeticError(name)
    checks += 1


def combine(*terms):
    out = {}
    for scalar, poly in terms:
        for word, value in poly.items():
            out[word] = (out.get(word, 0) + scalar * value) % P
    return {word: value for word, value in out.items() if value}


def multiply(a, b):
    out = {}
    for u, v in a.items():
        for w, z in b.items():
            if len(u) + len(w) <= DEGREE:
                key = u + w
                out[key] = (out.get(key, 0) + v * z) % P
    return {word: value for word, value in out.items() if value}


def power(a, n):
    result = ONE
    while n:
        if n % 2:
            result = multiply(result, a)
        a = multiply(a, a)
        n //= 2
    return result


def inverse(unit):
    # All normalized units have exponent dividing 25 since I^7=0.
    return power(unit, 24)


def plus_one(a):
    return combine((1, ONE), (1, a))


@cache
def group_word(word):
    result = ONE
    for letter in word:
        result = multiply(result, plus_one({letter: 1}))
    return result


@cache
def group_word_power(word, a):
    return power(group_word(word), a)


@cache
def power_on_word(word, a):
    # Expand the augmentation word on actual products of group generators.
    terms = []
    for size in range(len(word) + 1):
        for indices in combinations(range(len(word)), size):
            subword = "".join(word[i] for i in indices)
            terms.append(((-1) ** (len(word) - size), group_word_power(subword, a)))
    return combine(*terms)


@cache
def project_word(word):
    powers = [pow(7, j, 25) for j in range(4)]
    return combine(*[(pow(4 * a, -1, P), power_on_word(word, a)) for a in powers])


def project(poly):
    return combine(*[(c, project_word(w)) for w, c in poly.items()])


def component(poly, degree):
    return {word: c for word, c in poly.items() if len(word) == degree}


def rank(polys):
    pivots = {}
    for poly in polys:
        while poly:
            lead = min(poly)
            if lead not in pivots:
                pivots[lead] = combine((pow(poly[lead], -1, P), poly))
                break
            poly = combine((1, poly), (-poly[lead], pivots[lead]))
    return len(pivots)


def lie_bracket(a, b):
    return combine((1, multiply(a, b)), (-1, multiply(b, a)))


def monomials(n):
    return ["".join(t) for t in product("xy", repeat=n)]


def test_projection():
    lie = {1: [X, Y]}
    ranks = []
    for n in range(1, 6):
        if n >= 2:
            lie[n] = [lie_bracket(u, v) for i in range(1, n)
                      for u in lie[i] for v in lie[n - i]]
            unique = {tuple(sorted(v.items())) for v in lie[n] if v}
            lie[n] = [dict(v) for v in sorted(unique)]
        if n == P:
            lie[n].extend([power(X, P), power(Y, P)])
        graded = []
        for word in monomials(n):
            projected = project_word(word)
            check(all(len(w) >= n for w in projected), "filtration")
            check(project(projected) == projected, "idempotence")
            graded.append(component(projected, n))
        for primitive in lie[n]:
            check(component(project(primitive), n) == primitive, "primitive weight one")
        image_rank, lie_rank = rank(graded), rank(lie[n])
        ranks.append((image_rank, lie_rank))
        check(rank(graded + lie[n]) == image_rank, "Lie inclusion")
    check(ranks == [(2, 2), (1, 1), (2, 2), (3, 3), (12, 8)],
          "PBW cutoff and degree-five negative control")
    print("projection rank / restricted Lie rank in degrees 1 through 5:", ranks)


def conjugate(a, by):
    return multiply(multiply(inverse(by), a), by)


def evaluate_with_derivative(word, generators, errors):
    # Compute a group word and its right logarithmic variation from its letters.
    value, derivative = ONE, {}
    for letter in word:
        i = letter.lower()
        unit, error = generators[i], errors[i]
        if letter.isupper():
            unit = inverse(unit)
            error = combine((-1, conjugate(error, unit)))
        derivative = combine((1, conjugate(derivative, unit)), (1, error))
        value = multiply(value, unit)
    return value, derivative


def test_variation():
    generators = {i: group_word(i) for i in "xy"}
    cubic = {"x": {"xxx": 1}, "y": {"yyy": 1}}
    errors = {i: combine((1, v), (-1, project(v))) for i, v in cubic.items()}
    zero = {i: {} for i in "xy"}
    for word, depth in (("xyXY", 2), ("x", 1), ("xxxxx", 5),
                        ("xyXYx" + "yxYX" + "X", 3)):
        base, derivative = evaluate_with_derivative(word, generators, errors)
        check(all(len(w) >= depth for w in combine((1, base), (-1, ONE))), "word depth")
        check(project(derivative) == {}, "conjugation-equivariant projection")
        variations = {}
        for sign in (-1, 1):
            varied = {i: multiply(g, plus_one(combine((sign, errors[i]))))
                      for i, g in generators.items()}
            actual, _ = evaluate_with_derivative(word, varied, zero)
            variations[sign] = actual
            linear = multiply(base, plus_one(combine((sign, derivative))))
            defect = combine((1, actual), (-1, linear))
            check(all(len(w) >= depth + 4 for w in defect), "two-insertion cutoff")
        if word == "xyXY":
            second = combine((3, variations[1]), (3, variations[-1]), (-1, base))
            check(second == lie_bracket(cubic["x"], cubic["y"]) and second != {},
                  "nonzero quadratic error at the first excluded degree")


def test_inversion_alignment():
    # Substitution on one truncated generator gives whole linear operators.
    def compose(left, right):
        return combine(*[(c, power(left, len(word))) for word, c in right.items()])

    def iterator(image, count):
        result = X
        for _ in range(count):
            result = compose(image, result)
        return result

    sigma = combine((1, inverse(plus_one(X))), (-1, ONE))
    change = combine((1, X), (1, power(X, 2)))
    change_inverse = iterator(change, 24)
    check(compose(change, change_inverse) == X, "inverse change of generator")
    tau = compose(compose(change, sigma), change_inverse)
    check(sigma != tau and compose(tau, tau) == X, "distinct transported involution")
    u = compose(sigma, tau)
    check(iterator(u, 25) == X, "tangent-trivial automorphism has prime-power order")
    v = iterator(u, 13)
    check(compose(v, v) == u, "square root in the odd-order group")
    check(compose(v, tau) == compose(sigma, v) and component(v, 1) == X,
          "aligned inversion with preserved tangent")


def test_ceiling_group():
    # Test consecutive elementary transvections using the full matrix product.
    n = 6
    identity = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))

    def transvection(i, j, coefficient=1):
        return tuple(tuple((identity[a][b] + coefficient * int((i, j) == (a, b))) % P
                           for b in range(n)) for a in range(n))

    def matmul(a, b):
        return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(n)) % P
                           for j in range(n)) for i in range(n))

    current = transvection(0, 1)
    for j in range(1, n - 1):
        nxt = transvection(j, j + 1)
        comm = matmul(matmul(current, nxt), transvection(0, j, -1))
        current = matmul(comm, transvection(j, j + 1, -1))
        check(current == transvection(0, j + 1), "unitriangular commutator")
    check(current != identity, "nontrivial fifth dimension subgroup")


if __name__ == "__main__":
    test_projection()
    test_variation()
    test_inversion_alignment()
    test_ceiling_group()
    print(f"{checks} exact checks passed")

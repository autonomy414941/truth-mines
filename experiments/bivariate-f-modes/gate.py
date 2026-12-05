"""Exact checks for the joint profile, conditional counterexample and TP2 boundary."""

from fractions import Fraction as F
from math import comb


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def product(p, q):
    result = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            result[i + j] += a * b
    return result


def at(p, y):
    value = 0
    for c in reversed(p):
        value = value * y + c
    return value


def derivative(p):
    return [i * v for i, v in enumerate(p) if i]


def weights(u, e, b):
    """Binomial coefficients times the moments of Beta(e,u)."""
    moment = F(1)
    result = []
    for j in range(b + 1):
        result.append(comb(b, j) * moment)
        moment *= (e + j) / (u + e + j)
    return result


def conditional_numerator(u, e, b, x):
    # p(y) = E[(1+y+xS)^b], with S of law Beta(e,u).
    p = [0] * (b + 1)
    for j, v in enumerate(weights(u, e, b)):
        for i in range(b - j + 1):
            p[i] += v * x**j * comb(b - j, i)
    y, w, wx = [0, 1], [1, 1], [1 + x, 1]
    terms = [
        (b - 1, product(product(w, wx), p)),
        (-e - b, product(product(y, wx), p)),
        (-u - b, product(product(y, w), p)),
        (1, product(product(product(y, w), wx), derivative(p))),
    ]
    return [sum(k * term[i] for k, term in terms) for i in range(b + 3)]


def variations(signs):
    nonzero = [x > 0 for x in signs if x]
    return sum(a != b for a, b in zip(nonzero, nonzero[1:]))


def conditional_witness():
    # (n1,n2,nu1,nu2)=(40,50,40,41); x=n1*F1/nu1.
    u, e, b, x = F(40), F(1, 2), 25, 100
    q = conditional_numerator(u, e, b, x)
    tests = (16, 24, 36, 50)
    require([at(q, y) > 0 for y in tests] == [True, False, True, False]
            and all(at(q, y) != 0 for y in tests), "three sign changes")
    require(variations(q) == 3, "Descartes upper bound")
    signs = "".join("+" if k > 0 else "-" if k < 0 else "0" for k in q)
    print(f"Conditional score at {tests}: + - + -; coefficients ascending: {signs}")


def ode_controls():
    checks = 0
    # The first coefficients are obtained by expanding the original beta integral.
    for a in (F(1, 3), F(1), F(3, 2), F(5)):
        for b in (F(1, 2), F(2), F(7, 3)):
            for e in (F(0), F(1, 3), F(1), F(5, 2)):
                u = a + F(3, 4)
                c = u + e
                m = c + b
                for s in (a - 1, u / 2, u):
                    coeff = F(1)
                    for j in range(6):
                        next_coeff = -coeff * (m+j)*(u+j) / ((j+1)*(c+j))
                        # Substitute z^s sum h_j z^j into the conjugated ODE.
                        k = s + j
                        upper = (k+1)*k + (c-2*s)*(k+1) + s*(s+1-c)
                        lower = k*(k-1) + (m+u+1-2*s)*k + (m-s)*(u-s)
                        require(upper*next_coeff + lower*coeff == 0, "ODE residual")
                        coeff = next_coeff
                        checks += 1
    print(f"Conjugated differential equation: {checks} rational coefficient checks")


def kernel(z, u, e, b):
    # h(z) by the transformed beta integral at integer u,b.
    return at(weights(F(u), e, b), z) / (1 + z)**(u + b)


def minor(u, e, b, x1, x2, y1, y2):
    def h(x, y):
        return kernel(F(x, 1+y), u, e, b)
    return h(x1, y1)*h(x2, y2) - h(x1, y2)*h(x2, y1)


def shape_controls():
    # All deleted row and column factors are positive.
    for e in (F(0), F(1), F(3, 2)):
        require(minor(3, e, 2, 100, 200, 1, 3) > 0, "positive TP2 control")
    require(minor(3, F(1, 2), 2, 100, 200, 1, 3) < 0, "failed TP2 rectangle")
    # Shared denominator: a=3,b=2,c=1. Its unnormalised joint is x^2 y/(1+x+y)^6.
    def classical(x, y):
        return x*x*y/(1+x+y)**6
    origin = F(2, 3), F(1, 3)
    for end in [(F(4), F(2)), (F(1, 8), F(4)), (F(3), F(1, 12))]:
        previous = classical(*origin)
        for i in range(1, 13):
            x, y = (a + (b - a)*F(i, 12) for a, b in zip(origin, end))
            value = classical(x, y)
            require(0 < value < previous, "strict radial descent")
            previous = value
    print("All four TP2 rectangle signs and 36 strict radial descent comparisons passed")


if __name__ == "__main__":
    conditional_witness()
    ode_controls()
    shape_controls()

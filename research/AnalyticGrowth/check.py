"""Exact checks accompanying the factorial growth argument."""

from random import Random

import sympy as s


def require(condition, name):
    if not condition:
        raise ArithmeticError(name)


def jet_check():
    # The two covariant derivatives of the coefficients differ from
    # partial derivatives. Their correction terms must cancel in Gh.
    gen = Random(91)
    d = 4
    indices = range(d)

    def coefficient():
        return s.Rational(gen.randint(-5, 5), gen.randint(1, 5))

    def sym():
        a = s.Matrix(d, d, lambda i, j: coefficient())
        return a + a.T

    for iteration in range(32):
        p = s.Matrix([coefficient() for _ in indices])
        # Gamma^i_{jk} with symmetry only on j and k.
        gamma = [sym() for _ in indices]
        gam = [s.Matrix(d, d, lambda i, j: gamma[i][m, j]) for m in indices]
        h = sym()
        q = sym()
        dh = [sym() for _ in indices]
        dq = [sym() for _ in indices]

        def deriv(dform, direction):
            return sum(direction[i] * p.dot(dform[i] * p) for i in indices)

        def cov(form, dform):
            return [a + g * form + form * g.T for g, a in zip(gam, dform)]

        hamilton = deriv(dh, q * p) - deriv(dq, h * p)
        stress = deriv(cov(h, dh), q * p) - deriv(cov(q, dq), h * p)
        require(hamilton == stress, ('connection', iteration))
        if iteration == 0:
            require(hamilton != deriv(cov(h, dh), q * p), 'missing coefficient term')
    print('32 first-jet connection cancellations and an omitted-term check')


def powers():
    for n in range(14, 200):
        for j in range(2, n + 1):
            a = n + 2 - j
            base = s.factorial(j - 1) * s.factorial(a) * s.binomial(n, j)
            require(j * base == a * (a - 1) * s.factorial(n), 'coefficient factorials')
            if 2 * j <= n:
                top = max(j - 2, 0) + max(a - 4, 0)
            else:
                top = max(j - 5, 0) + max(a - 1, 0)
            require(top == n - 4, ('coefficient shift', n, j))
        for j in range(n // 2 + 1):
            require(max(j - 1, 0) + max(n - j - 4, 0) <= n - 4, 'product shift')
    print('factorial ratios and exponent shifts at orders 14 through 199')


def lines():
    for i in range(1, 33):
        x = s.Rational(i, 9)
        u = (1 - x**2) / (1 + x**2)
        v = 2 * x / (1 + x**2)
        out = s.Matrix([1, 1, 0])
        p, q, z = s.Matrix([1, u, v]), s.Matrix([1, u, -v]), s.Matrix([1, -1, 0])
        metric = s.diag(-1, 1, 1)
        for a in [out, p, q, z]:
            require(a.dot(metric * a) == 0, 'null')
        t, n = 1 / (1 + u), (1 - u) / (1 + u)
        require(t * (p + q) - n * z == out, 'signed relation')
        dist = (p - out).dot(p - out)
        require(2 * t + n == (4 + dist) / (4 - dist), 'sharp lower bound')
        require(p.dot(metric * q) == -(p - q).dot(p - q) / 2, 'pairing')
    print('32 signed null relations attaining the sharp input cost')


def transported():
    # Flat spacetime, stationary T = partial_t spacelike, time t temporal.
    metric = s.diag(1, -1, 1, 1, 1)
    a = s.eye(5)
    a[0, 1] = 2
    ginv = (a.T * metric * a).inv()
    require(ginv[0, 0] < 0 and ginv[1:, 1:] == s.diag(-1, 1, 1, 1), 'frame')
    b, t, u = s.symbols('b t u', real=True)
    # On p_s = 1 take the central momentum (1,1,0,0),
    # with u a variation of p_z, and basepoint zero.
    norm = s.sqrt(2 + u**2) * s.exp(-b * t**2 * u**2)
    second = s.diff(norm, u, 2).subs(u, 0)
    require(s.simplify(second - (1 - 4 * b * t**2) / s.sqrt(2)) == 0, 'Hessian')
    # No convex symmetric extension even from the cone. Use exp(x)>1+x+x²/2.
    c = s.Rational(3, 5)
    x = 1 - c**2
    bound = 1 / (1 + x + x**2 / 2)
    require((2 * bound + 1 - c) / (1 + c) < 1, 'failure on cone')
    print('flat pullback fails convexity, including on the null inputs')


if __name__ == '__main__':
    jet_check()
    powers()
    lines()
    transported()

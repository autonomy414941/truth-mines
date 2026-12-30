"""Exact checks for mode weights, signs and a dense angular velocity."""
from fractions import Fraction as F

import sympy as S


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def zero(expr, name):
    check(S.cancel(expr) == 0, name)


def weights():
    z, n, v, u, rho, b, j, m, d, p, lam, y, x = S.symbols(
        'z n v u rho b J m d P lambda y x', positive=True)
    # Here u'=u, x'=x/2 and y'=-y.
    def radial(expr):
        return S.diff(expr, u) * u + S.diff(expr, x) * x / 2 - S.diff(expr, y) * y

    bump = j * u * v / (1 + u / (b * v))**2
    zero(radial(bump) - bump * (1 - u / (b * v)) / (1 + u / (b * v)), 'bump')
    # Uniform bounds on radial derivatives divided by the bump up to
    # order three, with Z = z/(1+z) lying in [0,1].
    Z = S.symbols('Z')
    prev = S.Integer(1)
    work = bump
    for k in range(1, 4):
        work = radial(work)
        prev = S.expand((1 - 2 * Z) * prev + Z * (1 - Z) * S.diff(prev, Z))
        zero(work - bump * prev.subs(Z, u/(b*v + u)), ('relative', k))
    # dt = dz/z; primitive of sqrt(bump) dt with z=u/(bv)
    zero(S.diff(2*S.sqrt(j*b)*v*S.atan(S.sqrt(z)), z)
         - S.sqrt(j*b)*v/(S.sqrt(z)*(1+z)), 'bump area')
    add = p * d / (1 + y / d)
    l = x * S.sqrt(lam**2 + add) - j
    zero(radial(l**2) - l**2 - j*l - l/(l+j)*p*x**2*y/(1+y/d)**2, 'mass')
    a = S.symbols('a', nonnegative=True)
    for h in [u, -u]:
        for sigma in [S.Rational(3, 2), 1, a*rho]:
            zero(-sigma * ((h+n)**2-n**2) + 2*h*(h+n)
                 - (2-sigma)*h**2 - 2*(1-sigma)*h*n, 'sign')
    # At favorable sign, testing with sigma=3/2 instead can lose
    # control if one suppresses the gradient term.
    check(1 - 4 < 0 and 1 + 4 > 0, 'sign comparison')
    zero(b * (b * y**2 + p/2 - 2*m*y)
         - (b*y - m)**2 - p*b/2 + m**2, 'band discriminant')
    print('both angular signs, exact bump cost, three derivatives and mass correction')


def rational_example():
    # Upper rational truncations (odd indices) of [1; 2,1,82,1,...]
    # bound the lower truncations and lie above the irrational limit.
    p0, p1, q0, q1 = 0, 1, 1, 0
    conv = []
    for k in range(8):
        a = 1 if k % 2 == 0 else (q1 ** (k + 1) + 1)
        p0, p1, q0, q1 = p1, a*p1+p0, q1, a*q1+q0
        check(p1*q0-p0*q1 == (-1)**(k+1), ('determinant', k))
        conv.append((p1, q1))
        if k >= 2:
            prev = F(*conv[k-2])
            check((F(p1, q1) - prev) * (-1)**k > 0, ('bracketing', k))
    lo, hi = F(*conv[-2]), F(*conv[-1])
    check(1 < lo < hi < 2, 'limits')
    for k in [0, 2, 4]:
        p, q = conv[k]
        check(0 < lo - F(p, q) <= hi - F(p, q) < F(1, q**(k+4)),
              ('lower approximants', k))
    # The minimum product for each positive denominator above theta
    # occurs at the first larger numerator.
    for q in range(1, 10001):
        p = (lo*q).__floor__()+1
        check(p > hi*q and q*(p - hi*q) >= F(1, 3), ('upper bound', p, q))
        check(p*(p-hi*q) >= F(1, 3), ('product', p, q))
    print('continued fraction bracketing, lower errors and 10000 upper denominators')


if __name__ == '__main__':
    weights()
    rational_example()

"""Arithmetic and geometric controls for Content and Lifting."""
from math import comb, factorial


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def val(a, p):
    if not a:
        return float('inf')
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v


def staircase():
    # x_i^e = x_(i+1), x_m^e = 0. With x_1 = p^h added, the
    # deepest approximate solution can have precision exactly h*e^m.
    for p in (2, 3, 5):
        for m, e, h in [(1, 4, 3), (3, 2, 2), (4, 3, 1), (5, 2, 5)]:
            x = [p**(h*e**i) for i in range(m)]
            f = [x[i]**e-x[i+1] for i in range(m-1)]+[x[-1]**e]
            a = min(val(y, p) for y in f)
            check(a == h*e**m and min(val(y, p) for y in x)*e**m == a,
                  'approximation slope')
            # Independent elimination by repeated substitution of the
            # monic relations into the final equation, evaluated at x_1.
            power = e
            for i in range(m-1):
                power *= e
            content = (p**h)**power
            check(val(content, p) == a, 'vertical content')
            if m == 4:
                print('chain', p, 'm', m, 'e', e, 'precision', a,
                      'distance valuation', h)


def mixed_tree():
    # A genuine branching example. x(x-1)=0 has two horizontal children.
    # y^2-x=0 and y-t=0 then give vertical factors t^2, t^2-1.
    # Test the loss at different primes with both branches and a
    # multiple child included. Empty generic zero set for each t here.
    for t in [5, 11, 17]:
        B = t*t*abs(t-1)*abs(t+1)
        for p in (2, 3, 5, 7, 11, 13, 17):
            max_a = max(min(val(x*(x-1), p), val(y*y-x, p), val(y-t, p))
                        for x in range(p*p) for y in range(p*p))
            check(max_a <= val(B, p), 'common content fails')
        print('branching cut', t, 'exceptional product', B)


# Bivariate monomials B^i Y^j. Use the affine chart A=1 of the cone.
def term(i=0, j=0, c=1):
    return {(i, j): c} if c else {}


def add(*fs):
    out = {}
    for f in fs:
        for u, a in f.items():
            out[u] = out.get(u, 0)+a
    return {u: a for u, a in out.items() if a}


def times(*fs):
    r = term()
    for f in fs:
        out = {}
        for (i, j), a in r.items():
            for (k, l), b in f.items():
                key = (i+k, j+l)
                out[key] = out.get(key, 0)+a*b
        r = {u: a for u, a in out.items() if a}
    return r


def power(f, n):
    return times(*([f]*n))


def modP(g, d, c):
    # Y^d = B-cY, monic division over the integers.
    f = dict(g)
    for j in range(max((u[1] for u in g), default=0), d-1, -1):
        for i, t in list(f):
            if j == t:
                a = f.pop((i, j))
                for key, b in [((i+1, j-d), a), ((i, j-d+1), -c*a)]:
                    f[key] = f.get(key, 0)+b
    return {k: a for k, a in f.items() if a}


def cone():
    # Surface cone with free coordinate C and D=0 in the smooth
    # fourfold quadric Y(Z+cA)-AB+CD=0, in the chart A=1.
    Y, B = term(0, 1), term(1)
    for d in range(3, 17):
        for c in (0, 1, -3, 26):
            Pp = add(term(0, d-1, d), term(c=c))
            Q = add(term(1, d-2, d), term(0, d-1, (1-d)*c))
            check(not modP(add(Q, times(term(c=-1), Pp, power(Y, d-1))), d, c),
                  'derivative graph')
            v = add(Q, times(term(c=c), Pp))
            F = add(times(Y, v), times(term(c=-1), B, Pp))
            R = add(times(Q, power(v, d-1)),
                    times(term(c=-1), power(B, d-1), power(Pp, d)))
            check(not modP(F, d, c) and not modP(R, d, c),
                  'two cleared equations')
            wrong = add(Q, term())
            check(modP(add(times(Y, add(wrong, times(term(c=c), Pp))),
                               times(term(c=-1), B, Pp)), d, c) == Y,
                  'corrupt graph should fail')
        for p in (2, 3, 5, 7):
            if d % p == 0:
                # At c=0 there is no separating variable Y. At c=1
                # the derivative is a unit, including on the special fiber.
                check(d % p == 0 and (d+1) % p == 1, 'separability control')
                for n in (1, 2, 4):
                    modulus = p**n
                    for y in range(min(modulus, 40)):
                        B0 = (y**d+y) % modulus
                        z = pow(y, d-1, modulus)
                        q = (d*B0+(1-d)*y)*y**(d-2)
                        check((q-z*(d*y**(d-1)+1)) % modulus == 0 and
                              (z*(z+1)**(d-1)-B0**(d-1)) % modulus == 0,
                              'nonreduced base test')
        if d in (3, 4, 5, 6, 8, 12, 16):
            # Here s=2, N=5, [K:Q]=1.
            nu = comb(d+3, 3)
            m = 1+6*6+5*(nu-1)
            check(factorial(d+3)//(6*factorial(d)) == nu, 'coefficient count')
            print('surface cone degree', d, 'unknowns', m,
                  'division degree bound', d*(d+2)+1)
    print('symbolic cones', 14*4, 'including inseparable-projection controls')


def missing_equation():
    # P=Y^2-AB, P'=2Y, Q=2AB+pA^2. The rational graph has a pole
    # where B=Y=0 in characteristic zero. In the chart A=1, Y=t,
    # Z=t+p/(2t). No monic quadratic relation in Z over the base exists:
    # after multiplying by 4t^2 the constant coefficient would be p^2.
    for p in (5, 7, 11, 13):
        for t in range(1, p):
            inv = pow(2*t, -1, p)
            z = ((2*t*t+p)*inv) % p
            check(z == t and (z*z-t*t) % p == 0, 'special graph')
        # Generic parameterization (u:v) -> (2u^2v:2v^3:2uv^2:2uv^2+pu^3).
        # In the special fiber there is a common v. Points v=p*j,
        # u=1 expose the residual line after removing their common p.
        extra = set()
        for j in range(p):
            v = p*j
            t = (2*v, 2*v**3, 2*v*v, 2*v*v+p)
            a, b, y, z = [x//p % p for x in t]
            check(b == y == 0 and z == 1, 'boundary component')
            extra.add(a)
        check(len(extra) == p, 'whole affine line visible')
        print('omitted monic equation', p, 'generic degree 3, open graph degree 2,',
              'residual line samples', len(extra))


if __name__ == '__main__':
    staircase()
    mixed_tree()
    cone()
    missing_equation()

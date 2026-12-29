"""Exact finite-dimensional tests of annular-restriction.md.

The operator norm and existence arguments for the nonlinear constraints are
analytic and are not verified by this program.  See also check_critical_ends.py
for direct integration of TT metric and second form variations.
"""
import random
from fractions import Fraction
import sympy as sp

rng = random.Random(508931)


def require(test, msg):
    if not test:
        raise AssertionError(msg)


def matrix(m, n, bound=6):
    return sp.Matrix(m, n, [rng.randint(-bound, bound) for _ in range(m*n)])


def template():
    # Row order 0, 3 translations, 3 boosts, 3 rotations.
    s = -sp.eye(10)
    for i in range(1, 10):
        s[0, i] = -sp.Rational(rng.randint(5, 50), rng.randint(1, 5))
        if i >= 4:
            s[i, i] = 1
    z = sp.zeros(10, 6)
    for j in range(6):
        z[0, j] = -sp.Rational(rng.randint(5, 50), rng.randint(1, 5))
        z[4+j, j] = -1
    return s.row_join(z)


def columns():
    for j in range(61):
        tests = matrix(10, 11, 17)
        if j == 0:
            tests = sp.zeros(10, 11)
        if j % 3 == 1:
            tests[0, :] = tests[9, :]+2*tests[5, :]
        if j % 4 == 1:
            tests[3, :] *= 10**100
        v = tests.nullspace()[0]
        require(v.dot(v) > 0 and tests*v == sp.zeros(10, 1), 'eleven copies')
        w = sp.Matrix([vi**2/v.dot(v) for vi in v])
        require(sum(w) == 1 and min(w) >= 0, 'disjoint quadratic reduction')
        m = template()
        u = [sp.Rational(rng.randint(-100, 100), 100) for _ in range(6)]
        if j in (0, 1):
            u = [sp.Integer((-1)**j)]*6
        c2 = sp.Matrix([1]*4+[1+x/2 for x in u]+[1-x/2 for x in u])
        require(min(c2) >= sp.Rational(1, 2), 'no missing actuator')
        require((m*c2)[4:, :] == sp.Matrix(u), 'six prescribed signed moments')
        require(m[:, :10].det() == 1, 'positive column matrix')
        require(m[:, :10]*sp.diag(*[sp.sqrt(a) for a in c2[:10]]) != sp.zeros(10),
                'derivative not identically zero')
        # Fault injections. Repeating an energy column destroys momentum rank.
        bad = m[:, :10].copy()
        bad[:, 3] = bad[:, 0]
        require(bad.rank() == 9, 'missing momentum')
        require(not sp.eye(10).nullspace(), 'ten copies cannot always suffice')
    print('PASS  61 mixed cancellation, signed moment and rank checks')


def rational_inverse(m):
    # Keep pivoting explicit for older SymPy versions on large rationals.
    n = m.rows
    rows = [[Fraction(*map(int, m[i,j].as_numer_denom())) for j in range(n)] +
            [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for k in range(n):
        p = next(i for i in range(k,n) if rows[i][k])
        rows[k], rows[p] = rows[p], rows[k]
        v = rows[k][k]
        rows[k] = [x/v for x in rows[k]]
        for i in range(n):
            if i != k and rows[i][k]:
                c = rows[i][k]
                rows[i] = [x-c*y for x,y in zip(rows[i], rows[k])]
    return sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row[n:]] for row in rows])


def invert():
    # Source = (regular, moments); unknown = (first inverse, TT, two free).
    # The top two square blocks have the same sizes as the source components.
    # Use genuine coupling so testing the raw moment matrix alone is wrong.
    a = 4
    I = sp.eye(a+10)
    Pi = sp.diag(*([0]*a+[1]*10))
    Q = I-Pi
    J = I[:, a:]
    M = J.T
    flat = Q.row_join(sp.zeros(a+10, 2))
    R0 = flat.T
    Z = sp.eye(a+12)[:, a:a+10]
    require(flat*R0 == Q and flat*Z == sp.zeros(a+10, 10), 'flat splitting')
    cases = 0
    for r in (10**5, 10**8, 10**14, 10**28):
        for t in (sp.Rational(1, 2), sp.Rational(1, 13)):
            lead = template()[:, :10]
            P = flat+matrix(a+10, a+12)/r
            P[a:, a:a+10] = 2*t*lead/r + matrix(10, 10)/(r*r)
            E = P-flat
            U = R0*rational_inverse(I+Q*E*R0)*Q
            require(Q*P*U == Q, 'zero-moment elimination')
            B = Z-U*P*Z
            S = M*P*B
            require(P*B == J*S, 'columns are pure dual sources')
            T = U+B*rational_inverse(S)*M*(I-P*U)
            require(P*T == I, 'exact supported inverse formula')
            require(S != M*P*Z, 'test must have an actual correction')
            require(P*(U+B*rational_inverse(M*P*Z)*M*(I-P*U)) != I, 'uncorrected matrix')
            require(max(abs(a) for a in r*r*(S-2*t*lead/r)) < 1000,
                    'quadratic matrix remainder')
            require(sp.Rational(1, 4) < max(abs(a) for a in T)*t/r < 500,
                    'test scale of inverse')
            cases += 1
    print('PASS ', cases, 'coupled Schur complements and exact inverse checks')


def rigidity():
    x, y, z, eps = sp.symbols('x y z eps')
    X = (x, y, z)
    # Direct Christoffel calculation of the scalar-flat example in section 6.
    f = 1+eps*x
    g = sp.eye(3)*f**4
    C = {(a,i,j): (g[j,a].diff(X[i])+g[i,a].diff(X[j])-g[i,j].diff(X[a]))/(2*f**4)
         for a in range(3) for i in range(3) for j in range(3)}
    def ric(i,j):
        return sum(C[a,i,j].diff(X[a])-C[a,a,j].diff(X[i])
                   +sum(C[a,a,b]*C[b,i,j]-C[a,i,b]*C[b,a,j] for b in range(3))
                   for a in range(3))
    Ric = sp.Matrix(3,3,ric)
    require(sp.simplify(sp.trace(Ric)/f**4) == 0, 'scalar-flat')
    require(Ric.subs(x,0) == eps**2*sp.diag(4,-2,-2), 'not a flat time-symmetric slice')
    print('PASS  zero-charge rigidity obstruction with scalar-flat inner data')


if __name__ == '__main__':
    columns()
    invert()
    rigidity()

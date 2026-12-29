"""Exact checks for the Dickson products manuscript (Python 3 and SymPy).

The recurrence below uses Clebsch--Gordan and signed letters only. It
does not assume the proposed degree formula in generating the states.
"""
from itertools import product
from math import gcd

from sympy import Matrix, cancel, diff, expand, sqrt, symbols, discriminant, cos, pi, simplify


def check(condition, message):
    if not condition:
        raise ValueError(message)


def zero(expr, name):
    if cancel(expr) != 0:
        raise ValueError(name)


def surface():
    a, t, u, h, x, p, beta, s, W, X = symbols("a t u h x p beta s W X")
    # a denotes (x1/x2)^n, h denotes y^k.
    A, B, C = h-a, 1+t-(1+u)*h, u*h-t/a
    zero((2*A*x+B)**2-4*A*(A*x**2+B*x+C)
         - ((1-t)**2+(1-u)**2*h**2+(4*(u*a+t/a)-2*(1+t)*(1+u))*h),
         "quadratic discriminant")
    zero((4*(u*a+t/a)-2*(1+t)*(1+u))/((1-t)*(1-u))
         - (4*(u*a+t/a-1-t*u)/((1-t)*(1-u))+2), "beta")
    # d(x1/x2) wedge d(v1/v2): after removing the common x2^-2
    # and k*v1^(k-1)*v2, the bracket is -w.
    zero((a*x-t/(a*x))-h*(x-u/x)+(2*A*x+B)
         - (A*x**2+B*x+C)/x, "Jacobian")
    z = s+1/s
    for k in (3, 4, 6):
        rhs = s**(2*k)+1+(beta+2)*s**k
        wprime = diff(rhs, s)/(2*W)
        if k == 3:
            V = W*(s+1)/s**2
            x0, y0 = beta/(z+2), beta*V/(z+2)**2
            cubic, factor = X**3+9*X**2-6*beta*X+beta**2, -1
            disc = -27*beta**3*(beta+4)
        elif k == 4:
            V = W/s**2
            x0 = 2*(V+z**2)-4
            y0 = 2*z*x0
            cubic, factor = X**3+8*X**2-4*beta*X, 1
            disc = 256*beta**2*(beta+4)
        else:
            x0, y0 = z**2-2, W/s**3
            cubic, factor = X**3-3*X+beta+2, 2
            disc = -27*beta*(beta+4)
        zero(discriminant(cubic, X)-disc, "cubic discriminant")
        # Eliminate beta only AFTER differentiation (relative to the base).
        b = (W**2-s**(2*k)-1-2*s**k)/s**k
        zero((y0**2-cubic.subs(X, x0)).subs(beta, b), "Weierstrass equation")
        dx = diff(x0, s)+diff(x0, W)*wprime
        zero((W*dx-y0*factor*(s**(k-2)-1)).subs(beta, b), "invariant differential")
    print("Surface substitutions, discriminants and differentials passed")


def pencil():
    A, B, r, t, u = symbols("A B r t u")
    for second in (0, 1):
        if second == 0:
            z1, z2, v = A/B**2, A**2*B, (A/B**2)*(A**2*B)
            f = (A-B**2)*(A-t*B**2)*(A**2*B-1)*(A**2*B-u)
            zero(z1*z2**2-A**5, "unmixed base")
            labels = {(2*i+5, 4*i+5) for i in range(1, 5)}
            n2, pure = 10, (3, 7)
        else:
            z1, z2, v = A/B, A**4*B, (A/B)**2*A**4*B
            f = (A-B)*(A-t*B)*(A**4*B-1)**2*(A**4*B-u)**2
            zero(z1*z2-A**5, "mixed base")
            labels = {(2*i+5, i) for i in range(1, 5)}
            n2, pure = 5, (2, 3)
        p, q = (z1-1)*(z1-t), (z2-1)*(z2-u)
        if second == 0:
            U3, D2 = v**2*r/(p*q)**2, p*q*(r+1)
            X3, Y2 = (A**4*p*q/v**2)**3*U3, (A**6/v**2)**2*D2
        else:
            U3, D2 = v*r/(p**2*q), p*(r+1)
            X3, Y2 = (A**4*p*q/v)**3*U3, (A**6*q/v)**2*D2
        zero(Y2-X3-f, "pencil")
        pairs = [(i % 10, j % n2) for i, j in labels]
        check({i for i, j in pairs} == {1, 3, 7, 9}, "first rotations")
        check({j for i, j in pairs} == {1, n2-1, *pure}, "second rotations")
        check(all((i in (1, 9)) == (j in pure) for i, j in pairs), "crossing")
    print("Both rational pencils and their crossed rotations passed")


def rational_data():
    e = sqrt(5)
    phi = (1+e)/2
    for k, n, g, square in ((6, 10, e, 1), (3, 5, phi, phi), (4, 5, phi, 1)):
        lists = [[m for m in range(1, n) if gcd(m, n) == 1 and k*m < n*j]
                 for j in (1, k-1)]
        check(lists == [[1], [1, 3, 7] if n == 10 else [1, 2, 3]], "primitive forms")
        x = 2+2*cos(2*pi/n)
        v = 2*cos(2*pi/k)
        check(simplify(x*(x-2-v)-g*square**2) == 0, "first Hilbert entry")
        expected = {6: -e*phi, 3: -3*phi**2, 4: -2*phi**2}[k]
        check(simplify(x*(v-2)-expected) == 0, "second Hilbert entry")
        print("Primitive forms and Hilbert entries passed", (k, n), lists)
    check(all((-3*i) % 5 in {2, 3} for i in [1, 11, 19, 209]), "CM embedding")
    # Fricke and trace-zero anticommuting generators.
    x, v = symbols("x v")
    zero(2*x+v**2-x*v-2 - (2+(2-v)*(x-2-v)), "Fricke")
    gram = Matrix([[x**2/2-2*x, x**2/2-x*v],
                   [x**2/2-x*v, x**2/2-2*x]])
    T = Matrix([[1, 1], [1, -1]])
    check((T*gram*T.T/2).applyfunc(expand) ==
          Matrix.diag(x*(x-2-v), x*(v-2)).applyfunc(expand), "traces")


def tensor():
    # One non-CM vertex, all four labels, one real place at a time.
    states = {(0, 0, 0, 0, 0)}
    counts = []
    for size in range(8):
        expected = set()

        def generate(rest, prefix):
            if len(prefix) == 5:
                if rest % 2 == 0:
                    expected.add(prefix)
                return
            for i in range(-rest, rest+1):
                generate(rest-abs(i), prefix+(i,))

        for b in range(size+1):
            generate(size-b, (b,))
        check(states == expected, "degree criterion")
        counts.append(len(states))
        following = set()
        for state in states:
            for i in range(5):
                for sign in (1, -1):
                    if i == 0 and sign == -1 and state[0] == 0:
                        continue
                    following.add(state[:i]+(state[i]+sign,)+state[i+1:])
        states = following
    print("Tensor state counts at lengths 0 through 7", counts)
    # Sign criterion for every subset of the eight characters of F_2^3.
    for flags in product(range(2), repeat=8):
        labels = [i for i, j in enumerate(flags) if j]
        patterns = {tuple(f*(-1)**bin(h & a).count("1") for a in labels)
                    for h in range(8) for f in (1, -1)}
        # Detect even zero-sum subsets by collisions among sums of (1,label).
        partial = {0}
        for a in labels:
            partial |= {b ^ (8+a) for b in partial}
        independent = len(partial) == 2**len(labels)
        check(independent == (len(patterns) == 2**len(labels)), "affine test")
    f = [1+x+y-x*y for x, y in product([1, -1], repeat=2)]
    check(f == [2, 2, 2, -2] and max(abs(a) for a in f) < 4, "gap")
    print("All 256 sign sets passed. Level vs degree example", f, 2, 4)


if __name__ == "__main__":
    surface()
    pencil()
    rational_data()
    tensor()

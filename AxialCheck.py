"""Exact algebra for the smooth two-cone obstruction, Python 3 and SymPy.

Run under ordinary Python (no -O).  The two linear functionals are from
Truth Mines #787, SpacetimeRicci.lean, commit 413afa7b1c00d5370b3dd0f4befcf77daa537d10.
This calculation uses spherical components and does not require that archive.
See CurvatureObstruction.md for the analytic reduction and conventions.
"""
from functools import lru_cache
from itertools import product
import sympy as sy

if not __debug__:
    raise RuntimeError("assertions must be enabled")

s, z = sy.symbols('s z')
p = 1-z*z
q = sy.Rational
indices = range(4)                 # t, r, z = cos(theta), phi
w = (0, 0, 1, 1)
jets = {(i, j): sy.Symbol(f'f{i}{j}') for i in range(3) for j in range(3-i)}
f = jets[0, 0]
M = sy.diag(-1, 1, 1/p, p)
H = sy.zeros(4)
H[0, 3] = H[3, 0] = q(3, 2)*p*z*s*(s*s+1)
H[1, 3] = H[3, 1] = -q(3, 2)*p*z*(3*s*s-1)


def simplify(x):
    return sy.cancel(x)


def check(x):
    result = simplify(x)
    if result != 0:
        raise ArithmeticError(result)


def check_matrix(a):
    for x in a:
        check(x)


def d(x, i, degree):
    """Coefficient at r=1 of partial_i (r^degree x(t/r,z))."""
    if i == 3 or x == 0:
        return sy.S.Zero
    u, v = (1, 0) if i != 2 else (0, 1)
    y = sy.diff(x, s if u else z)
    for (a, b), t in jets.items():
        if a+b < 2 and x.has(t):
            y += sy.diff(x, t)*jets[a+u, b+v]
    return degree*x - s*y if i == 1 else y


def ricci_coefficients(pert, orders):
    """Coefficients of Ric(M+e H+d F) at r=1. Orders are powers (e,d)."""
    zero, unit, probe = (0, 0), (1, 0), (0, 1)
    fields = {zero: M, unit: H, probe: pert}
    inv = {zero: M.inv()}

    def minus(a, b):
        return a[0]-b[0], a[1]-b[1]

    for a in orders[1:]:
        inv[a] = -inv[zero]*sum(
            (fields[b]*inv[minus(a, b)] for b in (unit, probe)
             if minus(a, b) in inv), sy.zeros(4))
        inv[a] = inv[a].applyfunc(simplify)

    @lru_cache(None)
    def dg(a, i, j, k):
        return d(fields[a][i, j], k, w[i]+w[j])

    @lru_cache(None)
    def gamma(a, k, i, j):
        value = sum(inv[minus(a, b)][k, h] *
                    (dg(b, j, h, i)+dg(b, i, h, j)-dg(b, i, j, h))
                    for b in fields if minus(a, b) in inv for h in indices)
        return simplify(value*q(1, 2))

    def ric(a, i, j):
        linear = sum(d(gamma(a, k, i, j), k, w[i]+w[j]-1-w[k])
                     - d(gamma(a, k, i, k), j, w[i]-1) for k in indices)
        pair = sum(gamma(b, k, i, j)*gamma(minus(a, b), h, k, h)
                   - gamma(b, k, i, h)*gamma(minus(a, b), h, j, k)
                   for b in orders if minus(a, b) in inv
                   for h, k in product(indices, repeat=2))
        return simplify(linear+pair)

    out = {}
    for a in orders:
        t = sy.zeros(4)
        for i in indices:
            for j in range(i, 4):
                t[i, j] = t[j, i] = ric(a, i, j)
        out[a] = t
    return out


def leg2(x):
    return (3*x*x-1)/2


def leg4(x):
    return (35*x**4-30*x*x+3)/8


def axial(t):
    # Pair integral of bulk plus value of boundary at +1 minus its value at -1.
    r = -q(5, 4)*z*t[1, 3]
    y = q(5, 16)*p*t[2, 3]
    return leg2(s)*r + (3*s*s+1)*y/2, -s*y


def polar(t):
    a, b, c = t[0, 0], t[0, 1], t[1, 1]
    tr = p*t[2, 2]+t[3, 3]/p
    tf = p**2*t[2, 2]-t[3, 3]
    l2, l4 = leg2(z), leg4(z)
    tf2, tf4 = -q(3, 2)*tf, -q(15, 4)*(7*z*z-1)*tf
    y = s*s
    base = ((5-3*y)*a/16 + s*(3*y*y-8*y+11)*b/8
            + (13-3*y)*c/16 + 3*(4*y*y-3*y+1)*tr/16)
    second = ((-5*(3*y-1)*(5*y+4)*a/84 - 5*s*(5*y-1)*b/7
               - 5*(45*y*y+16*y-17)*c/168 + 5*(99*y*y-78*y-17)*tr/336)*l2
              + 5*(9*y*y-y+6)*tf2/168)
    fourth = (((10*y*y+63*y-89)*a/560 + s*(5*y+6)*b/70
               - (80*y*y-75*y-24)*c/280 - 3*(65*y*y-72*y+8)*tr/560)*l4
              + (60*y*y-51*y-2)*tf4/560)
    end = (5*s*tr*l2/21 - 5*s*tf2/42 - 33*s*tr*l4/560 + 11*s*tf4/1680)
    return base+second+fourth, end


def moments(pair):
    def integral(x, a):
        ans = sy.Poly(simplify(x), a).integrate().as_expr()
        return ans.subs(a, 1)-ans.subs(a, -1)
    bulk, ends = map(simplify, pair)
    return (integral(integral(bulk, z), s),
            integral(ends.subs(s, 1)-ends.subs(s, -1), z))


def angular_ibp(expr):
    expanded = sy.Poly(simplify(expr), s, z, *jets.values(), domain=sy.QQ).as_expr()
    c = {ij: expanded.coeff(jet) for ij, jet in jets.items()}
    check(expanded-sum(c[ij]*jet for ij, jet in jets.items()))
    a = []
    for i in range(3):
        terms = [c.get((i, j), sy.S.Zero) for j in range(3)]
        for endpoint in [-1, 1]:
            check(terms[2].subs(z, endpoint))
            check((terms[1]-sy.diff(terms[2], z)).subs(z, endpoint))
        a.append(terms[0]-sy.diff(terms[1], z)+sy.diff(terms[2], z, 2))
    return a


def adjoint(pair):
    a, b = map(angular_ibp, pair)
    check(a[0]-sy.diff(a[1], s)+sy.diff(a[2], s, 2))
    for endpoint in [-1, 1]:
        check((a[1]-sy.diff(a[2], s)+b[0]).subs(s, endpoint))
        check((a[2]+b[1]).subs(s, endpoint))
        check(b[2].subs(s, endpoint))


def probes():
    for i, j in [(0, 3), (1, 3), (2, 3), (0, 0), (0, 1), (1, 1), (0, 2), (1, 2)]:
        t = sy.zeros(4)
        t[i, j] = t[j, i] = p*f if j == 3 else f
        yield f"{i}{j}", j == 3, t
    yield "trace", False, sy.diag(0, 0, f/p, f*p)
    yield "tf", False, sy.diag(0, 0, f, -f*p**2)


def verify():
    curv = ricci_coefficients(sy.zeros(4), [(i, 0) for i in range(4)])
    check_matrix(curv[0, 0])
    check_matrix(curv[1, 0])
    for x in axial(curv[2, 0]):
        check(x)
    a = moments(axial(curv[3, 0]))
    b = moments(polar(curv[2, 0]))
    print("axial cubic bulk and ends", a)
    print("polar quadratic bulk and ends", b)
    print("difference", sum(a)-sum(b))
    check(sum(a)-sum(b)-q(16, 33))
    for name, odd, probe in probes():
        curv = ricci_coefficients(probe, [(0, 0), (1, 0), (0, 1), (1, 1)])
        first = axial(curv[0, 1])
        second = tuple(y-x for y, x in zip(polar(curv[0, 1]), axial(curv[1, 1])))
        adjoint(first if odd else second)
        for x in (second if odd else first):
            check(x)
        print("adjoints pass for", name)
    print("all identities verified over the rationals")


if __name__ == "__main__":
    verify()

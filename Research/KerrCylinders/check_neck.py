"""Local algebra for neck.tex.  Run with Python 3 and SymPy.  No PDE oracle."""
import sympy as S
from itertools import product

r, x, a, d, p, T, phi = S.symbols("r x a d p T phi", real=True)
R = S.Rational
sig, ss, A, D = r**2+a**2*x**2, 1-x**2, r**2+a**2, r**2-2*r+a**2
B = A**2-a**2*D*ss
w = 2*r*a/B
G = 1+x**2
L = 4*ss/G
P = S.Matrix([0, 0, 1])
Z = S.Matrix([1, 0, 0])
M = lambda v: v*v.T
cyl = S.diag(-4*sig*D/d**2/B, sig/ss, 0)+B*ss/sig*M(P+(a-2*w)/d*Z)
h = cyl.subs(r, 1)
kbar = d/2*cyl.diff(r).subs(r, 1)
h1 = S.diag(G, G/ss, L)
k1bar = L/2*(Z*P.T+P*Z.T)
# At r=1 and d^2=1-a^2 rationalize a by the tangent half-angle parameter.
def at_zero(e):
    # Keep the rational numerator factored. Denominators vanish at most quadratically.
    a0, b0 = S.fraction(S.together(e))
    for j in range(3):
        z = S.cancel(b0.subs(d, 0))
        if z != 0:
            return S.cancel(a0.subs(d, 0)/z)
        assert S.cancel(a0.subs(d, 0)) == 0
        a0, b0 = a0.diff(d), b0.diff(d)
    raise AssertionError("unexpected higher pole")
def endpoint(expr):
    e = expr.subs({a: (1-d**2)/(1+d**2), d: 2*d/(1+d**2)}, simultaneous=True)
    return at_zero(e)

for mat, expected in ((h, h1), (kbar, k1bar)):
    for e in mat-expected:
        assert S.cancel(endpoint(e)) == 0
print("interior cylinder and second form endpoint, all latitudes: OK")

# Pull back the unexpanded spacetime expression via the extremal BL map.
tu = S.Matrix([2/d, 0, 0, 0])
fr = S.Matrix([1/d, 0, 0, -1])
bg = S.diag(0, sig*d**2/D, sig/ss, 0)-sig*D/B*M(tu)+B*ss/sig*M(fr-w*tu)
lim = S.diag(-G*p**2, G/p**2, G/ss, 0) + L*M(S.Matrix([p, 0, 0, 1]))
for e in bg.subs({r: 1-d*p, a: 1})-lim:
    assert at_zero(e) == 0
coord = [T, p, x, phi]
for V in ([1, 0, 0, 0], [T**2+p**(-2), -2*T*p, 0, -2/p],
          [T, -p, 0, 0], [0, 0, 0, 1]):
    jac = S.Matrix(V).jacobian(coord)
    lie = jac.T*lim+lim*jac
    for v, c in zip(V, coord):
        lie += v*lim.diff(c)
    assert all(S.cancel(e) == 0 for e in lie)
print("extremal pullback, all 4 Killing equations: OK")
q, b, U, V = S.symbols("q b U V", positive=True)
lo = -3*U*b+V/b
hi = -U*q*b+3*V/(q*b)
assert S.cancel(lo-hi-(q-3)*(U*b+V/(q*b))) == 0
assert S.cancel((q*(U*b**2+V)+(U*(q*b)**2+V))/(q+1)-(U*q*b**2+V)) == 0
# At the strictness threshold equality is possible at both test radii.
for j in (1, 3):
    assert j+R(3, j) == abs(2*(j-R(3, j)))
print("two-radius certificate and equality test at 3: OK")

def check_constraints(H, K, point):
    # Geometry in (z, x, phi) at a latitude. Only the x derivatives survive.
    zero = S.zeros(3, 3)
    ind = range(3)
    def jets(g, n):
        return [g.diff(x, j).subs(x, point).applyfunc(S.factor) for j in range(n+1)]
    g, gx, gxx = jets(H, 2)
    l, lx = jets(K, 1)
    gi = g.inv()
    gix = -gi*gx*gi
    def dg(j):
        return (gx if j == 1 else zero)
    def ddg(j):
        return (gxx if j == 1 else zero)
    def lower(i, j, u, op):
        return (op(i)[j, u]+op(j)[i, u]-op(u)[i, j])/2
    ga = {}
    gax = {}
    for u, i, j in product(ind, repeat=3):
        ga[u, i, j] = sum(gi[u, m]*lower(i, j, m, dg) for m in ind)
        gax[u, i, j] = sum(gix[u, m]*lower(i, j, m, dg)+
                           gi[u, m]*lower(i, j, m, ddg) for m in ind)
    scalar = 0
    for i, j in product(ind, repeat=2):
        ric = gax[1, i, j]-(sum(gax[m, i, m] for m in ind) if j == 1 else 0)
        ric += sum(ga[m, n, m]*ga[n, i, j]-ga[m, j, n]*ga[n, i, m]
                   for m, n in product(ind, repeat=2))
        scalar += gi[i, j]*ric
    shape = gi*l
    sx = gi*lx+gix*l
    assert S.simplify(scalar+shape.trace()**2-(shape*shape).trace()) == 0
    for i in ind:
        div = sx[1, i]-(sx.trace() if i == 1 else 0)
        div += sum(ga[j, j, m]*shape[m, i]-ga[m, j, i]*shape[j, m]
                   for j, m in product(ind, repeat=2))
        assert S.simplify(div) == 0

cases = [(h1, k1bar/S.sqrt(G))]
for u in (R(1, 2), R(2, 9), R(1, 37)):
    vals = {a: (1-u**2)/(1+u**2), d: 2*u/(1+u**2)}
    cases.append((h.subs(vals), (kbar/S.sqrt(sig.subs(r, 1))).subs(vals)))
for y in (1, R(11, 8), R(3, 2)):
    f = 2/S.sympify(y)-1
    ds = S.diag(4*f, y**2/ss, y**2*ss)
    shape = S.diag(-1/(y**2*S.sqrt(f)), S.sqrt(f)/y, S.sqrt(f)/y)
    cases.append((ds, ds*shape))
assert shape.trace() == 0 and (shape*shape).trace() == 2/y**2
for hh, kk in cases:
    for x0 in (0, R(1, 2), -R(4, 7), R(49, 50)):
        check_constraints(hh, kk, x0)
print(len(cases)*4, "cylinder jets, Hamiltonian and three momenta: OK")

# Unintegrated principal charge density from two polarizations in a flat frame.
e, v, t, eta = S.symbols("e v t eta")
E = S.Matrix([[e, v], [v, -e]])
H, Hx, Hxx, J, Jx = S.symbols("H Hx Hxx J Jx")
der = lambda y: y.diff(H)*Hx+y.diff(Hx)*Hxx+y.diff(J)*Jx
qinv = S.eye(2)-eta*H*E+eta**2*H**2*E*E
B2, L2 = qinv*eta*Hx*E/2, qinv*eta*J*E
ham = -2*der(B2.trace())-B2.trace()**2-(B2*B2).trace()+L2.trace()**2-(L2*L2).trace()
mom = 2*(B2*L2).trace()+2*der(L2.trace())
sq = (E*E).trace()
assert S.expand(ham).coeff(eta, 2).expand() == S.expand(sq*(der(H*Hx)-Hx**2/4-J**2))
assert S.expand(mom).coeff(eta, 2).expand() == S.expand(sq*(Hx*J-2*der(H*J)))
print("quadratic charges, two independent polarizations: OK")

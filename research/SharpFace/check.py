"""Symbolic identities for SharpFace. No inference from sampled solutions."""
from itertools import product
from sympy import (Function, Matrix, Rational, diag, diff, expand, exp,
                   eye, factor, simplify, symbols, zeros)


def zero(e, label):
    if isinstance(e, Matrix):
        for i, entry in enumerate(e):
            zero(entry, (label, i))
    elif factor(e) != 0:
        raise AssertionError((label, factor(e)))


r, m, k = symbols("r m k", positive=True)
a = Function("a")(r)
b = Function("b")(r)
half = Rational(1, 2)


def radial(u, n):
    return diff(u, r, 2)+diff(u, r)/r+(m**2-n**2/r**2)*u


def raise_mode(u):
    return k*u/r-diff(u, r)


zero(radial(b/r**half, k)
     -(diff(b, r, 2)-(k**2/r**2-1/(4*r**2)-m**2)*b)/r**half,
     "radial conjugation")
zero(radial(raise_mode(a), k+1)-raise_mode(radial(a, k)), "angular shift")
zero(diff(raise_mode(a), r)+radial(a, k)-(k+1)/r*diff(a, r)
     -(m**2-k*(k+1)/r**2)*a, "first derivative of raised mode")

t, th, x, y = symbols("t theta x y")
coords = (r, t, th, x, y)
g = diag(1, 1, 3, r**2, 1)
g[1, 2] = g[2, 1] = 2
inv = g.inv()
om = Matrix([0, 1, 2, 0, 0])
nu = Matrix([0, 0, 0, 0, 1])
zero(g.det()+r**2, "density")
zero(inv*om-eye(5)[:, 1], "stationary direction")
zero(inv*nu-eye(5)[:, 4], "extra direction")
zero((inv[1, 1]+3), "time differential")


def grad(f):
    return Matrix([diff(f, i) for i in coords])


def pair(u, v):
    return (inv*grad(u)).dot(grad(v))


def wave(u):
    v = r*inv*grad(u)
    return sum(diff(v[i], c) for i, c in enumerate(coords))/r


f = Function("f")(r, th, x)
eta = Function("eta")(r, th, x)
alpha = Function("alpha")(r, th, x)
phi = eta*f
potential = alpha-2*pair(f, eta)-wave(phi)-pair(phi, phi)
zero(wave(f)-diff(f, r, 2)-diff(f, r)/r-diff(f, x, 2)/r**2+diff(f, th, 2),
     "stationary operator")
zero(expand((wave(exp(phi)*f)+potential*exp(phi)*f)/exp(phi))
     -wave(f)-alpha*f-2*eta*pair(f, f), "gauge")
s, c, ell, mu = symbols("s c ell mu", real=True)
zero((1-ell**2/mu)*c*c+((ell*c)**2+mu*s**2)/mu-(c**2+s**2), "cosine")

# Direct linearization of Christoffel symbols and all Ricci components.
h = f*(om*nu.T+nu*om.T)
di = -inv*h*inv
ids = range(5)


def gamma(i, j, k, q, v):
    return sum(v[i, l]*(diff(q[k, l], coords[j])+diff(q[j, l], coords[k])
                        -diff(q[j, k], coords[l])) for l in ids)/2


G = {p: gamma(*p, g, inv) for p in product(ids, repeat=3)}
H = {p: gamma(*p, g, di)+gamma(*p, h, inv) for p in G}


def riem(i, j, k, l):
    return diff(H[i, l, j], coords[k])-diff(H[i, k, j], coords[l])+sum(
        G[i, k, p]*H[p, l, j]+H[i, k, p]*G[p, l, j]
        -G[i, l, p]*H[p, k, j]-H[i, l, p]*G[p, k, j] for p in ids)


for j, l in product(ids, repeat=2):
    zero(sum(riem(i, j, i, l) for i in ids)+half*wave(h[j, l]), ("Ricci", j, l))
B = Matrix([0, -2, 1, 0, 0])
zero((g*B).dot(Matrix([sum(B[k]*riem(i, 1, k, 4) for k in ids)
                      for i in ids]))+diff(f, th, 2)/2, "curvature")

# The circle extension in the target, in two arbitrary base directions.
a1, a2, Y = symbols("a1 a2 Y")
p = Function("p")(a1, a2)
target = diag(1, 1, 1+2*p)
for i, var in enumerate((a1, a2)):
    zero(diff(target[2, 2], var)/2-diff(p, var), "circle forcing")
    zero(simplify(target.inv()[2, 2]*diff(target[2, 2], var)/2
                  -diff(p, var)/(1+2*p)), "circle mixed term")

print("radial shift, gauge, 25 linearized Ricci components, curvature and circle passed")

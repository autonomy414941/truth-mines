"""Exact rational check of the ingoing reference, independent of the Lean kernel.

Coordinates (t,r,s,phi,psi), s=sin(theta)^2 on the free chart. Uses
polynomials only, including on the horizon. See Proof.md for the axes.
Run with python3 and SymPy. No sampling or numerical tolerances.
"""
from itertools import permutations
from sympy import ZZ, ring

R, r, s, a, b = ring("r,s,a,b", ZZ)
I = range(5)
c, u = 1 - s, r**2
A, B = u + a**2, u + b**2
mu, sigma = (1+a**2)*(1+b**2), u+a**2*c+b**2*s
delta = (u-1)*(u-a**2*b**2)
zero = R.zero


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def matrix(entry):
    return [[entry(i, j) for j in I] for i in I]


def det(M):
    result = zero
    for p in permutations(I):
        term = R.one
        for i in I:
            term *= M[i][p[i]]
            if sum(p[j] > p[i] for j in range(i)) % 2:
                term = -term
        result += term
    return result


# Pull back the two plane differentials using |dn12|² = ds²/(4s)+s dphi²
# and |dn34|² = ds²/(4c)+c dpsi². Time t=v-r.
D = 4*s*c*sigma
q = [1, 1, 0, -a*s, -b*c]
G = matrix(lambda i,j: 4*s*c*mu*q[i]*q[j])
G[0][0] -= D
G[1][1] += D
G[2][2] += sigma*(A*c+B*s)
G[3][3] += D*A*s
G[4][4] += D*B*c
for i in (3,4):
    G[i][1] += D*q[i]
    G[1][i] += D*q[i]
require(4*det(G) == -u*sigma**2*D**5, "determinant")
# The inverse H/E. Compute the spacelike block by its three cofactors.
E = u*s*c*sigma
H = matrix(lambda i,j: zero)
H[0][0] = -E
H[2][2] = 4*u*s**2*c**2
H[1][1] = A*B*s*c
H[1][3] = H[3][1] = a*B*s*c
H[1][4] = H[4][1] = b*A*s*c
H[3][3] = (B-b**2*c)*c
H[4][4] = (A-a**2*s)*s
H[3][4] = H[4][3] = a*b*s*c
k = [-1,1,0,0,0]
H = matrix(lambda i,j: H[i][j]-mu*u*s*c*k[i]*k[j])
for i in I:
    for j in I:
        require(sum(G[i][l]*H[l][j] for l in I) == (D*E if i == j else zero),
                ("inverse", i, j))
require(H[1][1] == s*c*delta and H[0][1] == u*s*c*mu, "radial data")


def diff(x, i):
    return x.diff(r) if i == 1 else x.diff(s) if i == 2 else zero


# Γ^l_ij = C[l][i][j] / d. Divide exact common factors before products.
dg = [matrix(lambda i,j: D*diff(G[i][j], l)-G[i][j]*diff(D, l)) for l in I]
factor = 4*s*c
d = (2*E*D**2).exquo(factor)


def gamma(l, i, j):
    numerator = sum(H[l][m]*(dg[i][m][j]+dg[j][m][i]-dg[m][i][j]) for m in I)
    return numerator.exquo(factor)


C = [matrix(lambda i,j: gamma(l,i,j)) for l in I]


def derivative(x, i):
    return d*diff(x,i)-x*diff(d,i)


# Contract exactly in Coordinate.riemann order, including both off-diagonal orders.
for i in I:
    for j in I:
        ric = sum(derivative(C[l][j][i], l)-derivative(C[l][l][i], j)
                  + sum(C[l][l][m]*C[m][j][i]-C[l][j][m]*C[m][l][i] for m in I)
                  for l in I)
        require(ric == zero, ("Ricci", i,j))
print("PASS: determinant, inverse, radial data and 25 Ricci entries over ZZ[r,s,a,b]")

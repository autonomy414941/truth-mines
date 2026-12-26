"""Unit tests of CurvatureObstruction.md (5) and (6) in a spherical chart.

Independent azimuthally invariant probes only. The general identities use
the moving-frame proof. Requires AxialCheck.py and SymPy.
"""
from AxialCheck import sy, s, z, p, check, check_matrix, ricci_coefficients

y = (s+1)/2
g = sy.diag(1/p, p)
ginv = sy.diag(p, 1/p)
grad = lambda a: sy.Matrix([sy.diff(a, z), 0])
con = {(0, 0, 0): z/p, (0, 1, 1): p*z, (1, 0, 1): -z/p, (1, 1, 0): -z/p}


def div(u):
    out = sy.zeros(2, 1)
    for i in range(2):
        for j in range(2):
            term = sy.diff(u[j, i], z) if j == 0 else sy.S.Zero
            for k in range(2):
                term -= (con.get((k, j, j), 0)*u[k, i]
                         + con.get((k, j, i), 0)*u[j, k])
            out[i] += ginv[j, j]*term
    return out


def jet(order):
    a, b, c, d, e, h = sy.symbols('a b c d e h')
    alpha = a*(1+z)
    beta = sy.Matrix([b*(1+z*z), c*p*z])
    tau = d*(1-z*z)
    U = tau*g+sy.Matrix([[e*z, h*p*z*z], [h*p*z*z, -e*z*p*p]])
    V = sy.zeros(4)
    V[0, 0], V[1, 1] = alpha/2, -alpha/2
    V[0, 2:], V[1, 2:] = beta.T/2, beta.T/2
    V[2:, 0], V[2:, 1] = beta/2, beta/2
    V[2:, 2:] = U
    F = y**order*V/sy.factorial(order)
    L = 2*ricci_coefficients(F, [(0, 0), (0, 1)])[0, 1]
    I = L.subs(s, -1)
    if order == 1:
        check(I[0, 0]-I[1, 1]-alpha)
        check_matrix(I[2:, 2:]+tau*g)
        check_matrix(I[2:, 0]+I[2:, 1]-beta-grad(alpha)/2-div(U)+2*grad(tau))
    else:
        check(I[0, 0]+2*I[0, 1]+I[1, 1]+2*tau)
        check_matrix(2*L[2:, 2:].diff(s).subs(s, -1)-U+tau*g)
    print("entrance jet", order, "passed")


if __name__ == "__main__":
    jet(1)
    jet(2)

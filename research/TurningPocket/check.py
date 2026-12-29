"""Additional exact identities for the ring construction."""
from itertools import product
from sympy import (Matrix, Rational as R, cancel, cos, diag, diff, eye,
                   expand, factor, sin, sqrt, symbols, trigsimp)


def zero(e, label):
    if isinstance(e, Matrix):
        for i, x in enumerate(e):
            zero(x, (label, i))
    elif cancel(e) != 0:
        raise AssertionError((label, factor(e)))


def angles():
    phi, psi = symbols("phi psi")
    h, k = symbols("h k")
    a, b, E = symbols("a b E")
    S = Matrix([[cos(h)*cos(k)*E/a-2*E*b*sin(k)**2/a**2,
                 2*E*sin(h)*sin(k)/a], [2*E*sin(h)*sin(k)/a, 0]])
    f = a*cos(h)+b*cos(k)
    F = S*Matrix([diff(f, h), diff(f, k)])
    zero(trigsimp(diff(F[0], h)+diff(F[1], k)+E*cos(k)), "correction")
    for mat in (Matrix([[1, -2], [3, -8]]), Matrix([[127, -209], [503, -821]])):
        T = mat.inv()
        H = T*S*T.T
        grad = mat.T*Matrix([diff(f, h), diff(f, k)])
        flux = H*grad
        div = sum(mat[l, j]*diff(flux[j], (h, k)[l])
                  for j, l in product(range(2), repeat=2))
        zero(trigsimp(expand(div+E*cos(k))), "arbitrary integral phases")
    print("angular change cancels at every phase")


def compensate():
    a, b, c, d, e, f, z = symbols("a b c d e f z")
    B = Matrix([[a,b,c],[b,d,e],[c,e,f]])
    tau = (z-B.det())/(d*f-e**2)
    M = B+diag(tau,0,0)
    zero(M.det()-z, "volume")
    zero(M[1:, 1:]-B[1:, 1:], "stationary part")
    print("volume compensation preserves angular inverse")


def ring():
    # Finite independent check from the orbit block in Durkee's metric,
    # using the Schur complement after completing the time square.
    import runpy
    from pathlib import Path
    r = runpy.run_path(str(Path(__file__).with_name("certify.py")))
    x, y, a, nu, lam, d, H, G, A, B = [r[t] for t in
        ("x", "y", "a", "nu", "lam", "d", "H", "G", "A", "B")]
    F = G(x)*A(y)+G(y)*B(x)
    Fs = G(y)*A(x)+G(x)*B(y)
    J = (sqrt(nu)*lam*(x-y)*(1-x*x)*(1-y*y)
         *(1+lam**2-nu**2+2*(x+y)*lam*nu-x*y*nu*(1-lam**2-nu**2)))
    zero(expand(F*Fs+J**2-d**2*G(x)*G(y)*H(x,y)*H(y,x)), "determinant")
    schur = Matrix([[Fs, -J],[-J, -F]])/((x-y)**2*d**2*H(y,x))
    freq = Matrix([1,-a])
    inv = (x-y)**2*Matrix([[F,-J],[-J,-Fs]])/(G(x)*G(y)*H(x,y))
    zero(schur*inv-eye(2), "Schur complement")
    zero(freq.dot(inv*freq)-(x-y)**2*r["q"]/H(x,y), "physical potential")
    print("full two-angle potential from the orbit metric passed")


if __name__ == "__main__":
    angles()
    compensate()
    ring()

"""Exact model checks for the two directions of the optical criterion."""
import sympy as s


def pure_gauge():
    # These are ordinary flat coordinates. The angle of each null plane
    # depends on v. Freezing a and b at u=x=0 changes nothing.
    v,u,x,y,c,d = s.symbols("v u x y c d", real=True)
    J = s.Matrix([[1+d*x+c*d*u, c**2/2, c, 0],
                  [0,1,0,0],[u*d,c,1,0],[0,0,0,1]])
    g0 = s.Matrix([[0,-1,0,0],[-1,0,0,0],[0,0,1,0],[0,0,0,1]])
    A = s.Matrix([[1+d*x,0,0,0],[0,1,0,0],[u*d,0,1,0],[0,0,0,1]])
    assert (J.T*g0*J-A.T*g0*A).applyfunc(s.expand).is_zero_matrix
    assert J.det().expand() == 1+d*x
    H = (J*A.inv()).applyfunc(s.simplify)
    assert not H.has(d)
    assert (H.T*g0*H-g0).applyfunc(s.expand).is_zero_matrix
    print("Tilting Minkowski planes: exact isometry, no transverse derivative in H.")


def rosen():
    # r=log(-1/v). A transverse optical rotation of the strain lets the
    # shear be non-integrable with no degeneration at the face.
    r, rho, a, b, omega, alpha, beta = s.symbols(
        "r rho a b omega alpha beta", positive=True)
    L = s.diag(s.exp(2*b),s.exp(-2*b))
    J = s.Matrix([[0,-1],[1,0]])
    # alpha=d log(rho)/dr, beta=db/dr. Work in the rotating eigenbasis.
    X = s.simplify(L.inv()*(2*alpha*L+beta*L.diff(b)+omega*(J*L-L*J))/2)
    assert s.simplify(s.trace(X)-2*alpha) == 0
    val = s.trace(X*X)/2 - (alpha**2+beta**2+omega**2*s.sinh(2*b)**2)
    assert s.simplify(s.expand(val.rewrite(s.exp))) == 0

    R = 1+1/r
    A = s.diff(R,r)/R
    B = 1/r
    q = (r-2)/(r**2*(r+1))
    omega2 = (q-s.diff(B,r)**2)/s.sinh(2*B)**2
    # The only potentially nonzero Ricci component is -d_v theta-tr(chi^2).
    # Divide it by 2 exp(2r), using d_v=exp(r) d_r.
    assert s.simplify(A+s.diff(A,r)+A**2+s.diff(B,r)**2+omega2*s.sinh(2*B)**2) == 0
    assert s.limit(omega2,r,s.oo) == s.Rational(1,4)
    # Uniform lower bounds q>=1/(4 r^2), omega2>0 for r>=4.
    t = s.symbols("t")
    for val in [q-1/(4*r**2),q-s.diff(B,r)**2]:
        num,den = s.cancel(val).as_numer_denom()
        for F in [num,den]:
            assert min(s.Poly(F.subs(r,t+4),t).all_coeffs()) >= 0
            assert F.subs(r,4) > 0
    assert s.simplify(A+1/(r*(r+1))) == 0
    assert s.limit(-s.exp(r)*2*A,r,s.oo) == s.oo
    print("Rotating Rosen wave: Ricci=0, theta -> -infinity, L1 and L2 shear divergent.")


if __name__ == "__main__":
    pure_gauge()
    rosen()

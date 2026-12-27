"""Regression tests for kerr.tex. Run python3 check_kerr.py.
The finite-dimensional checks do not establish PDE decay or genericity.
"""
from math import factorial
import sympy as S

r, M, a, m, x, s, l, z, c = S.symbols("r M a m x s l z c")
I = S.I
D = r**2-2*M*r+a**2
A = r**2+a**2
d = S.diff(D, r)
K = A*s+I*m*a
Phi = S.Function("Phi")(r)
O = S.symbols("O")
lam = O + 2*I*m*a*s - 4*I*a*x*s + a**2*(1-x**2)*s**2


def exact(e):
    assert S.cancel(S.together(e)) == 0, e


def bl():
    # Original Boyer--Lindquist operator on Psi_0, s here is time frequency.
    potential = (-(A**2/D-a**2*(1-x**2))*s**2 - 4*M*a*r*I*m*s/D
                 + a**2*m**2/D + 4*a*(r-M)*I*m/D
                 + 4*(M*(r**2-a**2)/D-r-I*a*x)*s + O)
    # Differentiate exp(s*r_*+im*p)*Delta^(-2) B.
    L = (K-2*d)/D
    exact(2*D*L+3*d-(2*K-d))
    exact(D*(L**2+L.diff(r))+3*d*L+potential-(lam-4-6*r*s))
    # Laplace adjoint, with angular eigenvalue formally scalar.
    w, y = S.Function("w")(r), S.Function("y")(r)
    P = D*y.diff(r,2)+(2*K-d)*y.diff(r)+(lam-4-6*r*s)*y
    adj = D*w.diff(r,2)+(3*d-2*K)*w.diff(r)+(lam-10*r*s)*w
    J = D*w*y.diff(r)+((2*K-2*d)*w-D*w.diff(r))*y
    exact(J.diff(r)-w*P+adj*y)
    # Direct dimensional reduction of adjoint, Y=r^5 w in log radius.
    Y = S.Function("Y")(S.log(r))
    Q = S.Function("Y")(z)
    exact((r**5*adj.subs(w, Y/r**5).doit()).subs(S.log(r), z).doit()
          - ((D/r**2)*Q.diff(z,2)
             + ((3*d-2*K)/r-11*D/r**2)*Q.diff(z)
             + (30*D/r**2-5*(3*d-2*K)/r+lam-10*r*s)*Q))
    # Horizon Frobenius recurrence, ignoring the singular second solution.
    j, R, h = S.symbols("j R h")
    df = z*(z+h)
    kf = ((z+R)**2+a**2)*s+I*a*m
    pf = S.Poly(S.expand(df*j*(j-1)/1
                         + (2*kf-df.diff(z))*j*z
                         + (lam-4-6*(z+R)*s)*z*z), z)
    exact(pf.nth(1) - h*j*(j-1+(-1+2*kf.subs(z,0)/h)))
    exact(pf.nth(2) - (j*(j-3)+4*R*s*j+lam-4-6*R*s))
    exact(pf.nth(3) - 2*s*(j-3))
    print("BL spin +2 conjugation, bilinear flux, rescaled adjoint, indicial recurrence OK")


def stationary():
    # General hypergeometric identity in the monic normalization.
    for ell in range(2, 15):
        n = ell + 2
        p = sum(S.binomial(n, j)*S.rf(c+j, n-j)/S.rf(ell-1+j, n-j)
                * z**j for j in range(n+1))
        exact(z*(1+z)*p.diff(z,2)+(c-2*z)*p.diff(z)-n*(ell-1)*p)
        exact(p.coeff(z,n)-1)
        assert S.Poly(S.expand(p.subs(c,-1)),z).nth(1) == 0
        exact(p.subs({z:0,c:-1}))
        if ell == 2:
            exact(p.subs(z,0)-S.rf(c,4)/24)
            exact(p.subs(z,-1)-S.rf(c-1,4)/24)
            exact(p.subs(c,-1)-z**2*(1+z)**2)
            # Compare Gurriaran 2409.02670v2, Section 3 expression for A_m.
            h = S.symbols("h")
            Am = (3*D**2+(r-M)*(4*(a*a-M*M)+6*D)*I*a*m
                  -(2*D+6*(a*a-M*M)+4*(r-M)**2)*a*a*m*m
                  -4*(r-M)*I*a**3*m**3+2*a**4*m**4)/3
            Pm = S.expand(h**4*p.subs({z:(r-M-h/2)/h,c:-1+2*I*a*m/h}))
            exact(Pm.subs(h**4,16*(M*M-a*a)**2).subs(h**2,4*(M*M-a*a))-Am)
            t = S.symbols("t",real=True)
            for end in [0,-1]:
                P = p.subs({z:end,c:-1+I*t})
                exact(P*S.conjugate(P)-t**2*(1+t**2)**2*(4+t**2)/576)
    print("Monic stationary polynomials l=2..14, both endpoint moduli and a=0 OK")


def flux():
    f, g, f1 = S.symbols("f g f1")
    d1, d2 = S.symbols("d1 d2")
    w = r**-5+d1*r**-6+d2*r**-7
    B = r*f
    y1 = f+f1-A/D*g-a/D*I*m*B
    J = D*w*y1+((2*I*m*a-2*d)*w-D*w.diff(r))*B+2*A*w*g
    exact(S.limit(r**3*J,r,S.oo)-(2*f+f1+g))
    exact(S.limit(r**4*(2*(A*w).diff(r)+6*r*w),r,S.oo))
    exact(S.limit(D*w*4*r**3+((2*I*m*a-2*d)*w-D*w.diff(r))*r**4, r,S.oo)-5)
    print("Initial flux includes both time levels, infinity cancellation and factor 5 OK")

def energy():
    # q=-r. gamma=-rho^2 g^{-1}, S is sin(theta).
    S0, la = S.symbols("S0 la")
    G = S.Matrix([[-D,A,0,a],[A,-a*a*S0**2,0,-a],
                  [0,0,-1,0],[a,-a,0,-1/S0**2]])
    rho2 = A-a*a*S0**2
    exact(G.det()+rho2**2/S0**2)
    for Z in (S.Matrix([1,1,0,0]), S.Matrix([1-2*A/D,-1,0,0])):
        exact((Z.T*G*Z)[0] - (rho2+2*M*r))
    V = S.Matrix([0,1,0,a/A])
    X = S.Matrix([1,0,0,0])+la*V
    W = S.Matrix(S.symbols("Q T Y P"))
    Q,T,Y,P = W
    # Current and first order bulk coefficients.
    full = (G*W)[0]*W.dot(X) - W.dot(G*W)/2
    expanded = (-D*Q**2-2*la*D*Q*W.dot(V)+2*la*A*W.dot(V)**2
                +Y**2+(P/S0+a*S0*T)**2)/2
    exact(full-expanded)
    principal = -W.dot(G.diff(r)*W)/2+(G*W)[0]*W.dot(X.diff(r))
    drift = -2*d*Q*W.dot(X)
    exact(S.expand(principal+drift).coeff(Q,2)+3*d/2)
    print("Moving cap norms, stress and radial bulk coefficient OK")


def cauchy():
    R, u, w = S.symbols("R U W")
    # Master field derivatives expressed in D=R.
    n = R**2-R-6
    h0 = -(R+1)*u/4
    h1 = -w/4
    th0 = -R*w/4
    th1 = -n*u/4
    f = -(R*(h0+h1)+th0+th1)/2
    exact(f-((R**2-3)*u+R*w)/4)
    g = (((R-1)**2-3)*w+(R-1)*n*u)/4
    c0 = (R**2-1)*w+R*(R**2-4)*u
    exact((R+2)*f+g-c0/2)
    # Both signs of m carry two real quadratures for each parity.
    e,b,ep,bp = S.symbols("e b ep bp",real=True)
    for j in [1,2]:
        F = e+I*ep
        B = b+I*bp
        H = [F+I*B,(-1)**j*(S.conjugate(F)+I*S.conjugate(B))]
        exact(sum(q*S.conjugate(q) for q in H)-2*(e**2+ep**2+b**2+bp**2))
    print("Odd Cauchy projection and electric/magnetic separation OK")


if __name__ == "__main__":
    bl()
    stationary()
    flux()
    energy()
    cauchy()

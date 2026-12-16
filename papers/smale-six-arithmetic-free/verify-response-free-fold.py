"""Exact local algebra for response-free simple-fold continuation."""
import sympy as s


def check(ok):
    if not ok:
        raise RuntimeError("response-free fold invariant failed")


K,h,d,nu,ell,rho,theta=s.symbols("K h d nu ell rho theta",positive=True)
u=nu/(2*K)
a=(1-ell)/2
mean=K*(a*(u+d/2)**2+(1-a)*(u-d/2)**2)
Q=nu**2/(4*K)-ell*nu*d/2+K*d**2/4
check(s.expand(mean-Q)==0)


def D(expr):
    return d*s.diff(expr,d)-3*nu*s.diff(expr,nu)


form=9*nu**2/K-2*ell*nu*d+K*d**2
check(s.expand(D(D(Q))-form)==0)
# Even at either zero-fraction endpoint the log Hessian is strict.
check(s.expand(form-K*(d-ell*nu/K)**2-(9-ell**2)*nu**2/K)==0)

epsilon=rho**3
mass=epsilon**4
S=rho**18*theta**3
x,y,V,U,a1,a2=s.symbols("x y V U a1 a2")
a2=1-a1


def divides(expr,monomial):
    ratio=s.cancel(expr/monomial)
    check(s.fraction(ratio)[1].free_symbols.isdisjoint({rho,theta}))
    return s.Poly(ratio,rho,theta).as_expr()


for soft in (False,True):
    L=rho**(5 if soft else 6)*theta
    stiff_gap=(epsilon if soft else 1)*L*x
    soft_gap=L*y
    mean_stiff=epsilon**2*V**2+epsilon**3*U
    t1=mean_stiff+a2*stiff_gap
    t2=mean_stiff-a1*stiff_gap
    check(s.expand(a1*t1+a2*t2-mean_stiff)==0)
    for t in (t1,t2):
        divides(t,epsilon**2)
    divides(L**2,epsilon**3)
    divides(mass*t1,epsilon**6)  # outer mean stiff after distance^3 and force divisions
    divides(S*t1,epsilon**7)    # inner stiff after distance^3 and force divisions
    divides(S,epsilon**6)       # inner soft after distance^2 and force divisions
    denominator=epsilon*L if soft else L
    divides(S*stiff_gap,L**3*denominator)
    divides(S*soft_gap,L**3*denominator)
    divides(h*stiff_gap+epsilon*soft_gap,denominator)
    divides(epsilon*stiff_gap+epsilon*soft_gap,denominator)
    divides(epsilon*stiff_gap+epsilon**2*soft_gap,denominator) # distant stiff difference
    divides(epsilon**2*stiff_gap+epsilon*soft_gap,denominator) # distant soft difference

# On the positive outlier sheet, the outer normal and relative slopes.
k=s.symbols("k",positive=True)
v=k**(-s.Rational(1,4))
check(s.simplify(2*k*v+2/v**3-4*k*v)==0)
w=(4*k*v)**(-s.Rational(1,3))
check(s.simplify(4*k*v+2/w**3-12*k*v)==0)
print("Response-free fold: log-gap coercivity and both outer-pair scales verified")

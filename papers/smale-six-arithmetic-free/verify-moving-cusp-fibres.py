"""Exact algebra replays for the moving-cusp local chart audit."""
import sympy as s


def zero(expr):
    if s.cancel(expr) != 0:
        raise RuntimeError(f"unverified identity: {expr}")


# The weighted projected force defect of a short pair, with signed Cartesian gaps.
a,S,dx,dy,J,p1,p2=s.symbols("a S dx dy J p1 p2")
T1,T2=s.Matrix([1,p1]),s.Matrix([1,p2])
gap=s.Matrix([dx,dy])
r=a*T1.dot(-(1-a)*S*J*gap)+(1-a)*T2.dot(a*S*J*gap)
zero(r-a*(1-a)*S*J*(p2-p1)*dy)
# The unprojected weighted mean cancels even when a=0 or 1.
zero(a*(-(1-a))*S*J+(1-a)*a*S*J)

# The analytic factors for each collapsing-outer chart.
t,e,c,xi,chi,H,q,b,d,lam=s.symbols("t e c xi chi H q b d lam", positive=True)
for Q,F in [(t*c,t**2),(t*e,t**2*e),(t*e*c,t**2*e)]:
    # Introduce cube-root variables t = xi_t^3 and e = xi_e^3.
    xt,xe=s.symbols("xt xe",positive=True)
    Q,F=(u.subs({t:xt**3,e:xe**3}) for u in (Q,F))
    X=s.expand_power_base(F**s.Rational(1,3))
    quotient=s.cancel(Q/X)
    if quotient.as_powers_dict().get(xt,0)<=0:
        raise RuntimeError("inner stiff Taylor remainder fails to shrink")
    zero((Q*X*b)**2/(F*Q)-quotient*b*b)
    zero((Q*X*b)**2/Q-F*quotient*b*b)
    zero((F*Q**3*b**3)/(Q*X*b)**3-1)
    zero((F*Q**3*b**3)/(Q*b)**3-F)
    zero((F*Q**3*d**3)/(Q*d)**2/(F*Q*d)-1)
    zero((F*Q**3*lam)/(Q**2*F*Q)-lam)

# Secondary quadratic fold and simultaneous cubic fold.
K,Q,C,J,D=s.symbols("K Q C J D",nonzero=True)
quad=s.solve([J-C-K*D,C+2*K*D+2*J],[C,J],dict=True)[0]
zero((2*K-6*J/D).subs(quad)-4*K)
zero(quad[J]+K*D/3)
cubic=s.solve([J+3*K*Q*D+K*D**2,-6*K*Q*D-3*K*D**2+2*J],[Q,J],dict=True)[0]
zero(cubic[Q]+5*D/12)
zero(cubic[J]-K*D**2/4)
zero(1-3*K*cubic[Q]**2-(1-25*K*D**2/48))
zero((-6*K*(Q+D)-6*J/D).subs(cubic)+5*K*D)
zero((-2*J).subs(cubic)+K*D**2/2)

# The Weierstrass check's cubic fixture, for arbitrary split a.
x=s.symbols("x")
f1=-K*(x-(1-a)*D)**3
f2=-K*(x+a*D)**3
mean=a*f1+(1-a)*f2
diff=s.cancel((f2-f1)/D)
zero(diff.subs(D,0)+3*K*x*x)
zero(s.resultant(mean,diff,x)+K**5*D**6)
print("moving-cusp exact fixtures: projection, three scale tables, cubic/quadratic folds, Weierstrass resultant")

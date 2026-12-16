"""Exact checks for multiple tangential torque roots at moving scalar primaries."""

from fractions import Fraction as R
import sympy as s


def need(ok):
    if not ok:
        raise RuntimeError("moving scalar multiple-root invariant failed")


# Radius and ordinate intervals enclose the older exact scalar-site replay.
for data in [
    ("0.395", "0.396", "3.576", "0.63", "0.64", "1.26"),
    ("0.203", "0.205", "11.125", "0.53", "0.55", "1.06"),
]:
    lo,hi,cmax,rlo,rhi,dlo=map(R,data)
    need(rlo*rlo < R(1,4)+lo*lo <= R(1,4)+hi*hi < rhi*rhi)
    need(R("0.866")**2 < R(3,4) and R("0.866")+lo>dlo)
    upper=-R(25,4)*lo*(R(3,4)-hi*hi)/rhi**7
    upper+=R(3,4)*hi/rlo**5+R(7,2)*cmax/dlo**4
    need(upper<0)
    print("Strict upper bound on 5A+B:",float(upper))

theta=s.symbols("theta",real=True)
A,B,u,v=s.symbols("A B u v",real=True)
f=u*s.sin(2*theta)+v*s.cos(2*theta)-3*A*s.sin(3*theta)-B*s.sin(theta)
rhs=3*s.sin(theta)*(5*A*(4*s.cos(theta)**2-1)-B)
# Verify the derivative identity via the Laurent representation.
z=s.symbols("z",nonzero=True)
def sn(k):
    return (z**k-z**(-k))/(2*s.I)
def cs(k):
    return (z**k+z**(-k))/2
need(s.expand(15*A*sn(3)-3*B*sn(1)-3*sn(1)*(5*A*(4*cs(1)**2-1)-B))==0)
need(s.expand(s.diff(f,theta,2)+4*f-15*A*s.sin(3*theta)+3*B*s.sin(theta))==0)

# Cubic limiting pair: weighted mean and divided difference.
u,d,K,alpha,beta,ell,kappa=s.symbols("mid gap K alpha beta ell kappa")
a=(1+ell)/2
def force(x):
    return beta+alpha*x+K*x**3
left,right=force(u-d/2),force(u+d/2)
difference=s.cancel((right-left)/d-kappa/d**3)
mean=s.expand(a*right+(1-a)*left)
red=s.rem(s.Poly(mean,u),s.Poly(difference,u),u).as_expr()
P=2*alpha*d**3+2*K*d**5+kappa
Q=3*beta*d**3+s.Rational(3,2)*ell*kappa*d
need(s.cancel(3*d**3*red-P*u-Q)==0)
elim=s.Poly(s.expand(P*P*(kappa-alpha*d**3-K*d**5/4)-3*K*d**3*Q*Q),d)
need(elim.degree()==15 and elim.LC()==-K**3)

N,H=s.symbols("N H",real=True)
q=H*H*N*N/(4*K)+ell*H*N*d/2+K*d*d/4
def logder(x):
    return d*s.diff(x,d)-3*N*s.diff(x,N)
q2=s.expand(logder(logder(q)))
need(s.expand(K*q2-(K*d+ell*H*N)**2-(9-ell**2)*H*H*N*N)==0)

# Both smooth error monomials retain analytic factors in the cubic chart.
t,D,n,V,L=s.symbols("t D n V L",positive=True)
eta=t**5*L
error=D*(t*t*n)*(t*V)*(D+t*V)
for x in (eta,error):
    need(s.cancel(x/t**3).is_polynomial(t,V,D))
for x in (eta*t*V,error):
    need(s.cancel(x/(t**3*V)).is_polynomial(t,V,D))
print("Multiple-root charts: torque multiplicity, cubic eliminant and log-gap form verified")

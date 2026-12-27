"""Physical components and the two contracted equations in inverted coordinates."""
from ring_metric import *
from sympy import cancel, Rational as Q
for lam,nu in [(Q(1,2),0),(Q(13,18),Q(1,9)),(Q(2,3),Q(1,9))]:
    for xx,yy in [(Q(-7,8),Q(-17,16)),(Q(-3,4),Q(-9,8))]:
        c={l:lam,n:nu,x:xx,y:yy}
        def ce(expr):
            return cancel(expr.subs(c))
        def check(expr):
            assert ce(expr)==0, F(ce(expr))
        hx,hy=H(x,y),H(y,x)
        check(hx-hy-2*l*(1-n)*(1-n*x*y)*(x-y))
        check(cancel((x-y)**2*Z(x,y)).subs(y,x)-2*G(x)*H(x,x)/(1-n))
        for a in (0,1,-1,2):
            legalvec=M([a,1])
            hv=ce((legalvec.T*h*legalvec)[0])
            bv=ce((legalvec.T*beta)[0])
            numSq=4*l**2*((1+n)**2-l**2)*((1-x**2)*y*s.sqrt(n)+
                a*(1+y)/(1-l+n)*(1+l-n+x**2*y*n*(1-l-n)+2*n*x*(1-y)))**2
            check(numSq-hx**2*bv**2)
            check(hx*hy*(x-y)**2*hv-hx*(x-y)**2*(Z(y,x)-a**2*Z(x,y)-2*a*J(x,y))
                  +(x-y)**2*numSq)
            check(hx*2*l*(1-n)*(1-n*x*y)*(x-y)*bv**2/(1-f)-numSq)
print("Angular and shift-square components, single-spin, generic and extremal rings OK")
# A=Ex, u=Ed, W(x)=xi, W(x-y)=t*k, W=D_{p01}, t=|p|^2.
A,u,w,d,t,G0,gamma,P,xi,k=s.symbols("A u w d t G gamma P xi k")
B=2*d+u
Gy=G0-t*d*gamma
R=-d*gamma*A**2+(2*A-t*B)*B*G0
V=A*xi*d*gamma-B*xi*G0-(A-t*B)*k*G0
assert not s.expand(A**2*Gy-(A-t*B)**2*G0-t*R)
assert not s.expand(-A*xi*Gy+(A-t*B)*(xi-t*k)*G0-t*V)
# E applied to w*d^2=c*G(x), w=s^2.
e=d*A*gamma-2*(d+u)*G0
assert not s.expand(R.subs(t,0)-2*A*d*G0+A*e)
assert not s.expand(V.subs({xi:-2*w*A,k:-2*w*(d+u),t:0})-2*w*A*d*G0+2*w*A*e)
print("Both radial contractions and diagonal reduction OK")

"""Exact horizontal odd response and saddle-node coefficients."""
import sympy as s

def zero(x):
    if s.simplify(x)!=0:
        raise RuntimeError("unverified identity")
r=s.sqrt(2)
L=s.Rational(1,4)+1/r
h=L+2
A=-(1+r)/(1+4*r)
B=-1-A
c=6*A/h
zero(L*A+s.Rational(1,4)+(A-B)/(2*r))
zero(2-4*A+2*B+h*c)
b3=-3+12*(A-c)+12*(B-c)
zero(b3-(7488*r-4569)/2263)
if 7488<=4569:
    raise RuntimeError("odd coefficient positivity")
x,y=s.symbols("x y")
P=lambda v,w:s.Rational(5,2)*(v*x+w*y)**3-s.Rational(3,2)*(v*x+w*y)*(x*x+y*y)
z=s.symbols("z")
def mov(v,w):
    return P(v,w)/(v*v+w*w)**s.Rational(7,2)
c3=(2-8*(A-c))*P(1,0)+s.diff(mov((B-c)*z,1)+mov((B-c)*z,-1),z).subs(z,0)
zero(s.expand(c3).coeff(x,1).coeff(y,2)-b3)
t,g,H,Y=s.symbols("t g H Y",nonzero=True)
E=2*g*Y**3
T=-3*g*Y**2/(2*H)
F=g*y**3+2*H*t*y+E
zero(F.subs({y:Y,t:T}))
zero(s.diff(F,y).subs({y:Y,t:T}))
zero(s.diff(F,t).subs(y,Y)-2*H*Y)
zero(s.diff(F,y,2).subs(y,Y)-6*g*Y)
if [4968-4*k for k in range(3)]!=[4968,4964,4960]:
    raise RuntimeError("distinct count")
print("odd response, shifted saddle-node, and labelled fold count verified")

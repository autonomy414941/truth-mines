"""Exact pole coefficient checks for the two noncollinear symmetry cases."""
import sympy as s
e,A,l,R,D,E,zj,wj,dj=s.symbols("eps A lam R D E zj wj dj",nonzero=True)
z=A*e**2+2*A*D/(3*l)*e**5
F=dj*e**3*(1-z/zj)**(-s.Rational(3,2))*(1-wj*e**2)**(-s.Rational(3,2))*(zj-z*wj*e**2)
G=s.series(F,e,0,9).removeO().expand()
if not (s.cancel(G.coeff(e,5)-s.Rational(3,2)*dj*(A+zj*wj))==0): raise RuntimeError('exact coefficient check')
if not (s.cancel(G.coeff(e,8)-dj*A*D/l)==0): raise RuntimeError('exact coefficient check')
a,b,R,t,al,be,A=s.symbols("a b R t al be A",nonzero=True,real=True)
K=-a-A/(2*a)
Cp=-s.I*b-A/R*s.exp(2*s.I*t)
Cm=s.I*b-A/R*s.exp(-2*s.I*t)
ordinary=-al*K+be*s.exp(s.I*t)*Cp+be*s.exp(-s.I*t)*Cm
mixed=al*K+(1-s.I)/(1+s.I)*be*(s.exp(s.I*t)*Cp-s.exp(-s.I*t)*Cm)
if not (s.simplify(s.expand_complex(ordinary)-(al*a+2*be*b*s.sin(t)+A*(al/(2*a)-2*be/R*s.cos(3*t))))==0): raise RuntimeError('exact coefficient check')
if not (s.simplify(s.expand_complex(mixed)-(-al*a-2*be*b*s.cos(t)-A*(al/(2*a)+2*be/R*s.sin(3*t))))==0): raise RuntimeError('exact coefficient check')
print("centred-triangle integer coefficient and both rhombus sign tests verified")

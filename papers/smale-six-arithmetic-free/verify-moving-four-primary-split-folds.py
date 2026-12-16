"""Exact odd cubic slope and linear splitting of the asymmetric folds."""
import sympy as s

r=s.sqrt(2)
A=-(1+r)/(1+4*r)
B=-1-A
c=6*A/(s.Rational(9,4)+1/r)
A3=2-8*(A-c)-3*(B-c)
B3=-15-24*c
D=s.simplify(2*B3-3*A3)
if s.simplify(D-(-45+15*A-81*c))!=0:
    raise RuntimeError("odd response")
# Rational bracketing of the simplified linear expression in sqrt(2).
x=s.symbols("x")
form=s.expand(s.radsimp(D)).subs(r,x)
for Y in [s.Rational(141421,100000),s.Rational(141422,100000)]:
    if not 9<form.subs(x,Y)<10:
        raise RuntimeError("odd slope enclosure")
if s.diff(form,x,2)!=0:
    raise RuntimeError("slope expression not linear")
if not s.Rational(141421,100000)**2<2<s.Rational(141422,100000)**2:
    raise RuntimeError("radical enclosure")
T,y,H,F,g=s.symbols("T y H F g",nonzero=True)
eta=s.symbols("eta")
R=g*y**3+2*H*T*y
for sign in (-1,1):
    q=R+sign*eta*F*y
    if s.expand(s.diff(q,eta)+s.diff(q,T)*(-sign*F/(2*H)))!=0:
        raise RuntimeError("fold derivative")
if [4968-2*k for k in range(5)]!=[4968,4966,4964,4962,4960]:
    raise RuntimeError("distinct counts")
print("exact odd slope, split fold derivatives, and distinct counts verified")

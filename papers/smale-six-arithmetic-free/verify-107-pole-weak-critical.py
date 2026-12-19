"""Exact elimination of a double weak derivative on the FT circle."""
from sympy import Poly, Rational, cancel, diff, expand, factor, gcd, resultant, symbols

y,r,t=symbols("y r t")
x=1+y
w=1+r/y
L=cancel(-Rational(3,2)/x-diff(w,y)/(2*w))
E=cancel(L*L+diff(L,y)+2*L/y).as_numer_denom()[0]
D=cancel(r*y**4*L**2-x**3*w).as_numer_denom()[0]
P=(569349*r**10-1218770*r**9+3886185*r**8-5103318*r**7
   +4949290*r**6-3419490*r**5+1798827*r**4-731220*r**3
   +213426*r**2-38076*r+3125)
Res=factor(resultant(E,D,y))
assert cancel(Res/(r**6*(r-1)**4*P)).is_Rational
assert Res!=0
for a,b in [(0,Rational(1,4)),(Rational(1,4),Rational(1,2)),(Rational(1,2),1)]:
    cert=Poly(sum(c*(a+b*t)**i*(1+t)**(10-i)
                  for (i,),c in Poly(P,r).terms()),t)
    assert cert.degree()==10 and min(cert.all_coeffs())>0
assert min(Poly(expand(P.subs(r,1+t)),t).all_coeffs())>0
L=L.subs(r,1)
E1=cancel(L*L+diff(L,y)+2*L/y).as_numer_denom()[0]
D1=cancel(y**4*L**2-(y+1)**3*(1+1/y)).as_numer_denom()[0]
assert Poly(gcd(E1,D1),y).degree()==0
print("no double weak derivative at any regular complex point for r>0")

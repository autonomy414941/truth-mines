#!/usr/bin/env python3
"""Exact resultant for negative-d real-sheet phase exclusion."""
import sympy as s
x,z,m=s.symbols('x z m')
T=x+s.I*z; U=x-s.I*z
P=(1+T*T)*T**3*(1-U*U)**2*(T*T-U*U)**2+(1+U*U)*U**3*(1-T*T)**2*(T*T-U*U)**2+(T*T+U*U)*T**3*U**3*(1-T*T)**2*(1-U*U)**2
coeff=s.Poly(s.expand(P),z).terms()
assert all(j%2==0 for (j,),v in coeff)
Q=s.expand(sum(c*(m-x*x)**(j//2) for (j,),c in coeff)/2)
g=m-2*x*x+x*m*m
H=512*x**14+896*x**12-512*x**11+992*x**10-688*x**9+880*x**8-604*x**7+436*x**6-293*x**5+157*x**4-66*x**3+22*x**2-5*x+1
assert s.expand(s.resultant(Q,g,m)-32*x**7*(x-1)**3*(2*x+1)**2*H)==0
assert all(c>=0 for c in s.Poly(H.subs(x,-x),x).all_coeffs()) and H.subs(x,0)==1
G=25*x**7-254*x**6+1094*x**5-2440*x**4+2697*x**3-778*x**2-1040*x-24
a,b=s.Rational('-0.432'),s.Rational('-0.420')
assert s.Poly(G,x).count_roots(a,b)==0 and G.subs(x,a)<0
print('negative real projection phase exclusion and reciprocal trace verified')

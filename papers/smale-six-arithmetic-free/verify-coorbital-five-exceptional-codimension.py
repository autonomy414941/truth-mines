#!/usr/bin/env python3
"""Degree-preserving exact specialization for the mixed phase resultant."""
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ
R,y=ring('y',ZZ)
T,v=ring('v',R)
r=R(2)
# Common denominator: v*(1-v)^4*(1+v)*(r+1+v)^4*(1+(r+1)*v)^4
x1=(1+v)**3*(r+1+v)**4*(1+(r+1)*v)**4
x2=-v*r**3*(r-1-v)**2*(1-v)**4*(1+(r+1)*v)**4
x3=-r**3*((r-1)*v-1)**2*(1-v)**4*(r+1+v)**4
F=sum(z*z for z in (x1,x2,x3))-2*(x1*x2+x2*x3+x1*x3)
for signs in [(1,1,-1),(1,-1,1)]:
 a,b,c=(1+s*y**3 for s in signs)
 Q=((v+1)*(a*a*v+b*b)+r**3*c*c*v)**2-4*a*a*b*b*v*(v+1)**2
 P=F.resultant(Q)
 assert P.degree() == 264
 K=P.gcd(R.from_dict({m:c*(-1)**m[0] for m,c in P.items()}))
 assert K.degree() == 0
 print(f'B=(1,1,2), phases={signs}: resultant degree 264, sign-reflection gcd degree 0')

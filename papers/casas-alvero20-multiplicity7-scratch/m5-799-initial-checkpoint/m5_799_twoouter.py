import sympy as S
from itertools import combinations
from collections import Counter
y,z,x=S.symbols('y z x')
for i,j in combinations(range(4),2):
 v=[0]*4;v[i]=y;v[j]=z;b,c,d,e=v
 q4=-2*e;q3=8*d*d+3*d*e;q2=-5*c**3-4*c*c*e-4*c*d*d+8*c*d*e;q1=3*b**4+7*b**3*e+(d*d-2*d*e)*b*b+10*q2*b
 q5=16;K=7*q1+16*q2+5*q3+6*q4+12*q5;q0=-K-q5-q4-q3-q2-q1
 Q=K*x**12+q5*x**5+q4*x**4+q3*x**3+q2*x*x+q1*x+q0
 A=S.div(Q.subs(x,y),y-1,y)[0];B=S.div(Q.subs(x,z),z-1,z)[0]
 A=S.Poly(A,z,domain=S.GF(19).poly_ring(y));B=S.Poly(B,z,domain=S.GF(19).poly_ring(y))
 Z=S.Poly(A.resultant(B),y,modulus=19)
 print(i,j,Z.degree(),[(f.degree(),n) for f,n in S.factor_list(Z)[1]],flush=True)
 with open('m5-799-twoouter.in','a') as w:
  projs=[(0,Z),(1,S.Poly(B.as_expr().subs(y,1),z,modulus=19)),(2,S.Poly(A.as_expr().subs(z,1),y,modulus=19))]
  for mode,p in projs:
   for f,n in S.factor_list(p)[1]:
    print(i,j,mode,f.degree(),*(int(f.nth(k))%19 for k in range(f.degree()+1)),file=w)
  print(i,j,1,1,18,1,file=w)

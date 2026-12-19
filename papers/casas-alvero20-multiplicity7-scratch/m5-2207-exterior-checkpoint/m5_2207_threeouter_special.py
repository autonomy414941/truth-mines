import sympy as S
from itertools import combinations
y,z,x=S.symbols('y z x');cap=S.GF(19).poly_ring(y)
with open('m5-2207-threeouter-special.in','w') as fin,open('m5-2207-threeouter-special-polys.in','w') as fp:
 for pattern in combinations(range(4),3):
  for fixed in pattern:
   i,j=[k for k in pattern if k!=fixed]
   v=[0]*4;v[fixed]=1;v[i]=y;v[j]=z;b,c,d,e=v
   q4=10*e;q3=17*d*d+4*d*e;q2=6*c**3+c*c*e+c*d*d+17*c*d*e;q1=4*b**4+3*b**3*e+(14*d*d+10*d*e)*b*b+10*q2*b
   q5=15;K=7*q1+16*q2+5*q3+6*q4+12*q5;q0=-K-q5-q4-q3-q2-q1
   Q=K*x**12+q5*x**5+q4*x**4+q3*x**3+q2*x*x+q1*x+q0
   A=S.div(Q.subs(x,y),y-1,y)[0];B=S.div(Q.subs(x,z),z-1,z)[0]
   R=S.Poly(A,z,domain=cap).resultant(S.Poly(B,z,domain=cap))
   Z=S.Poly(R,y,modulus=19)
   for k,T in enumerate((A,B)):
    P=S.Poly(T,z,y,modulus=19)
    for (u,v),c0 in P.terms(): print(fixed,i,j,k,u,v,int(c0)%19,file=fp)
   ps=[(0,Z),(1,S.Poly(B.subs(y,1),z,modulus=19)),(2,S.Poly(A.subs(z,1),y,modulus=19))]
   for mode,p in ps:
    for f,n in S.factor_list(p)[1]:print(fixed,i,j,mode,f.degree(),*(int(f.nth(k))%19 for k in range(f.degree()+1)),file=fin)
   print(fixed,i,j,1,1,18,1,file=fin)
   print(fixed,i,j,Z.degree(),flush=True)

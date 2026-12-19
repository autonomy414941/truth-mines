import sympy as S
from math import comb
t,e,z,c=S.symbols('t e z c')
P=lambda q,vs:S.Poly(q,*vs,modulus=19)
F=P(sum(e**i for i in range(10)),(e,)).factor_list()[1]
for mode in [0,1]:
 E=[]
 for f,m in F:
  C1=(e**3-e)-11*e*(e**2-e);B0=(e**6-e)
  if mode:B0+=(e**4-e)*4-66*4*e**2*(e**2-e)
  B0+=-1001*e**4*(e**2-e)
  if mode:
   q3=(-P(B0,(e,))*S.invert(P(C1,(e,)),f))%f
  else:
   if not (P(B0+16*C1,(e,))%f).is_zero:continue
   q3=P(16,(e,))
  E.append((f,q3))
 print(mode,[(f.as_expr(),q3.as_expr()) for f,q3 in E],file=__import__('sys').stderr)
 out=open(f'mult8-m6-fz-border-D0-{mode}.in','w');print(len(E),file=out)
 for f,P3 in E:
  q3=P3.as_expr();q4=4 if mode else 0
  q2=-11*q3*e-66*q4*e*e-1001*e**4
  q=[0,-z-1-q2-q3-q4,q2,q3,q4,0,1]
  Q=z*t**10+sum(q[j]*t**(j-1) for j in range(1,7));H8=sum(comb(8+j,8)*q[j]*t**(j-1) for j in range(1,7))
  H9=sum(comb(8+j,9)*q[j]*t**(j-1) for j in range(1,7));H11=sum(comb(8+j,11)*q[j]*t**(j-3) for j in range(3,7))
  O=[c,c,Q,H8,H9,H11,q[1],q[3],z,1,1,1,1,1]
  d=f.degree();print(d,*[int(f.nth(h))%19 for h in range(d+1)],file=out)
  for p0 in O:
   w={}
   for (i,j,r,h),a in P(p0,(t,z,c,e)).terms():w[i,j,r]=w.get((i,j,r),0)+a*e**h
   w={k:P(x,(e,))%f for k,x in w.items()}
   A=[(*k,*[int(x.nth(h))%19 for h in range(d)]) for k,x in w.items() if not x.is_zero]
   print(len(A),file=out)
   for r in A:print(*r,file=out)


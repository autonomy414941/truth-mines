import sympy as S
from math import comb
b,c,d,t=S.symbols('b c d t');A=[1,b,c,d];p=19
q=[0]*4+[1]
for i in reversed(range(4)):
 q[i]=S.Poly(-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,5)),b,c,d,modulus=19).as_expr()
K=-sum(q);Q=S.Poly(K*t**11+sum(v*t**i for i,v in enumerate(q)),t,b,c,d,modulus=19)
D=Q.exquo(S.Poly(t-1,t,b,c,d,modulus=19)).as_expr()
F=S.Poly(D.subs(t,b),b,c,d,modulus=19)
# To impose distinct b,c use a second exact divided difference.
DD=S.Poly(D-D.subs(t,b),t,b,c,d,modulus=19).exquo(S.Poly(t-b,t,b,c,d,modulus=19)).as_expr()
G=S.Poly(DD.subs(t,c),b,c,d,modulus=19)
def lc(f):
 assert f.degree(d)==1
 return S.Poly(f.as_expr(),d).all_coeffs()
a,b0=lc(F);e,f=lc(G);R=S.Poly(a*f-e*b0,b,c,modulus=19)
print('generic eliminating equation',R.total_degree(),len(R.terms()),flush=True)
print('first degrees',[(S.Poly(u,b,c,modulus=19).total_degree(),len(S.Poly(u,b,c,modulus=19).terms())) for u in [a,b0,e,f]],flush=True)
# R vanishes for all distinct nonzero b,c if those solve the two linear equations.
for z in [b,c,b-1,c-1,b-c]:
 Z=S.Poly(z,b,c,modulus=19);k=0
 while not R.rem(Z):R=R.exquo(Z);k+=1
 print('removed',z,k,flush=True)
print('remaining',R.total_degree(),len(R.terms()),flush=True)
# Cases a=0 satisfy b0=0 as well. Do not infer b,c are distinct merely from generation.
open('mult8-m4-outer-linear-data','w').write(str([a,b0,e,f,R.as_expr()]))

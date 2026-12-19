import sympy as S
from math import comb
t,c,z,L=S.symbols('t c z L')
k=19
def red(e,vs):return S.Poly(e,*vs,modulus=19)
for mode in (0,1):
 for C in (0,1):
  q3=z if mode else 16;q4=4 if mode else 0
  q2=-11*q3*C-66*q4*C*C-1001*C**4
  q=[0,-L-1-q4-q3-q2,q2,q3,q4,0,1]
  P=red(L*t**10+sum(q[j]*t**(j-1) for j in range(1,7)),(t,L,z))
  H8=red(sum(comb(8+j,8)*q[j]*t**(j-1) for j in range(1,7)),(t,L,z))
  H9=red(sum(comb(8+j,9)*q[j]*t**(j-1) for j in range(1,7)),(t,L,z))
  H11=red(sum(comb(8+j,11)*q[j]*t**(j-3) for j in range(3,7)),(t,L,z))
  if mode:
   path=f'mult8-m6-fz-border-{mode}-{C}.in'
   v=[P,H8,H9,H11,0,q[1],q[3],L,1,1,1,1,1,1,1,1]
   open(path,'w').write('\n'.join(str(red(x.as_expr() if hasattr(x,"as_expr") else x,(t,L,z)).as_expr()).replace('**','^').replace('L','e').replace('z','c') for x in v)+'\n')
  else:
   P,H8,H9=[red(x.as_expr(),(t,L)) for x in (P,H8,H9)]
   a=S.Poly(S.resultant(P.as_expr(),H8.as_expr(),t),L,modulus=19)
   b=S.Poly(S.resultant(P.as_expr(),H9.as_expr(),t)*q[1],L,modulus=19)
   G=S.gcd(a,b);print(mode,C,G.factor_list(),flush=True)
   for g,m in G.factor_list()[1]:
    if g.degree()!=1:continue
    x=-int(g.nth(0))%19
    if not x:continue
    p=S.Poly(P.as_expr().subs(L,x),t,modulus=19)
    gs=[S.gcd(p,S.Poly(v.as_expr().subs(L,x),t,modulus=19)).as_expr() for v in (H8,H9)]
    print('lambda',x,'p',p.as_expr(),'gcds',gs,flush=True)
print('done')


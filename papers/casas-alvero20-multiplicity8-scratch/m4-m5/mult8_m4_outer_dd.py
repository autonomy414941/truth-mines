import sympy as S
from itertools import product
from math import comb
x,y,z,t=S.symbols('b c d t')
for B in product(range(5),repeat=3):
 if max(B)>4:continue
 if list(dict.fromkeys(i for i in B if i>1))!=list(range(2,1+max(B,default=1))):continue
 U=(0,1,x,y,z);A=[1]+[U[j] for j in B];V=[a for a in (x,y,z) if a in A]
 g=[0]*4+[1]
 for i in reversed(range(4)):
  g[i]=S.expand(-sum(comb(8+h,8+i)*g[h]*A[i]**(h-i) for h in range(i+1,5)))
 k=-sum(g)
 Q=S.Poly(k*t**11+sum(q*t**j for j,q in enumerate(g)),t,*V,modulus=19).as_expr()
 # Newton divided differences dehomogenize at the known outer witness at ratio 1.
 E=[];P=Q
 for u in [1,*V]:
  v=S.Poly(P,t,*V,modulus=19).div(S.Poly(t-u,t,*V,modulus=19))
  P=v[0].as_expr()
  if u!=1:E.append(v[1].as_expr())
 if not V:continue
 print('start',B,[S.Poly(f,*V).total_degree() for f in E],flush=True)
 G=S.groebner(E,*V,order='grevlex',modulus=19)
 if G.is_zero_dimensional:G=G.fglm('lex')
 print('done',B,[(p.total_degree(),len(p.terms())) for p in G.polys],flush=True)
 open('mult8-m4-outer-'+''.join(map(str,B))+'.gb','w').write(str(list(G)))

exec(open('check_mult9_143_proj.py').read().split('for idx')[0])
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from check_outer_111 import gd
p=P.subs(d,1)
K=S.solve(S.diff(p,t).subs(t,1),l)[0]
K=sum(int(w.p)*pow(int(w.q),-1,19)*b**i*c**j for (i,j),w in S.Poly(K,b,c).terms())
Q=S.Poly((p-p.subs(t,1)).subs(l,K),t,b,c,modulus=19).as_expr()
assert a not in Q.free_symbols and a not in K.free_symbols
relation=S.Poly(p.subs({l:K,t:1}),a,b,c).clear_denoms()[1].as_expr()
F=[z*Q.subs(t,z) for z in (b,c)]
J=S.groebner(F,b,c,modulus=19)
print('low basis',len(J.polys),[G.total_degree() for G in J.polys],flush=True)
L=list(J)
open('143-collision-bc.log','w').write(str(L))
for f,_ in S.Poly(L[-1],c,modulus=19).factor_list()[1]:
 Z=S.groebner([f.as_expr(),*L[:-1]],b,c,modulus=19);R=Z.polys[0].as_expr()
 B=[]
 if f.degree()>1:
  E=MonogenicFiniteExtension(f.monic());assert R.coeff(b)==1
  B=[(E,E.convert(b-R),E.convert(c))]
 else:
  C=-int(f.monic().TC())%19
  for g,_ in S.Poly(R,b,modulus=19).factor_list()[1]:
   E=MonogenicFiniteExtension(g.monic());B.append((E,E.convert(b),E.convert(C)))
 for E,B0,C0 in B:
  from functools import reduce
  def ev(q):
   return sum((E.convert(int(z.p)*pow(int(z.q),-1,19)%19)*B0**i*C0**j for (i,j),z in S.Poly(q,b,c).terms()),E.zero)
  K0=ev(K)
  if not K0:continue
  qq=S.Poly(Q.subs(t,a),a);hh=S.Poly(relation,a)
  u=[ev(qq.nth(i)) for i in range(qq.degree()+1)]
  v=[ev(hh.nth(i)) for i in range(hh.degree()+1)]
  G=gd(u,v,E)
  if len(G)<=1:continue
  print('profiles',E.mod.degree(),str(B0),str(C0),'K',str(K0),'a gcd',G,flush=True)

exec(open('check_mult9_223_b.py').read().split('Ag=S.Poly')[0])
from itertools import combinations
Q2=S.cancel((Q-A*t)/t**2)
for j in range(3,-1,-1):
 for zeros in combinations((c,d,e),j):
  Z=dict.fromkeys(zeros,0)
  Y=[x for x in (c,d,e) if x not in zeros]
  F=[(Q2.subs(t,x)).subs(Z) for x in Y]+[A.subs(Z)]
  if not Y:print(zeros,[int(p)%19 for p in F],flush=True);continue
  J=S.groebner(F,*Y,modulus=19,order='grevlex',method='f5b')
  print(zeros,'GB',len(J.polys),[p.total_degree() for p in J.polys],flush=True)
  if J.is_zero_dimensional:
    W=J.fglm('lex'); print(zeros,'lex', [p.total_degree() for p in W.polys],flush=True)
    open('223-b-reduced-'+str(j)+'-'+''.join(map(str,zeros))+'.log','w').write(str(list(W)))

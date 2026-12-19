exec(open('check_mult9_143_a_chart.py').read().split('for br')[0])
from time import monotonic
D=S.Poly(H2,d,b,c,modulus=19).monic()
print('H2',D.as_expr(),flush=True)
for name,G in [('zero',[v.subs(d,0) for v in F[:2]]),('equal',F+[H2]),('collision',F+[d*S.diff(Q,t).subs(t,d)])]:
 if len(argv)>1 and name not in argv[1:]:continue
 if name=='equal':
  G=[D.as_expr()]+[S.Poly(f,d,b,c,modulus=19).rem(D).as_expr() for f in F]
 V=(b,c) if name=='zero' else (b,c,d)
 J=S.groebner(G,*V,modulus=19,method='f5b')
 print(name,[g.total_degree() for g in J.polys],flush=True)
 open('143-a-'+name+'-direct.log','w').write(str(list(J)))

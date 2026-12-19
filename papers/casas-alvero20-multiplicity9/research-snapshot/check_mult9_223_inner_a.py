exec(open('check_mult9_223_proj.py').read().split('for j in')[0])
from itertools import product
Z={a:1,l:0};A=P.subs(Z).subs(t,1);Q=S.cancel((P.subs(Z)-A)/(t-1))
V=(b,c,d,e)
for js in sorted(product((0,1,2),repeat=4),key=lambda j:j.count(2)):
 R={x:j for x,j in zip(V,js) if j!=2};W=[x for x in V if x not in R]
 L=[A.subs(R)]+[Q.subs(t,x).subs(R) for x in W]
 if not W:
  z=int(L[0])%19
  if not z:print(js,'point',flush=True)
  continue
 J=S.groebner(L,*W,modulus=19,method='f5b')
 if list(J)==[1]:continue
 print(js,[g.total_degree() for g in J.polys],list(J) if len(W)<=1 else '',flush=True)
 open('223-inner-a-'+''.join(map(str,js))+'.log','w').write(str(list(J)))

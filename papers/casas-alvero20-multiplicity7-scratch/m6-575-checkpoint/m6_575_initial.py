from weighted_pivot import initial_forms
import sympy as S
from collections import defaultdict
ks=[7,8,9,10,11,12,16]
vars=S.symbols('a b c d e f r x')
H,Q=initial_forms(575,dict(zip(ks,range(7))),[1]*8,6,15,7)
q=defaultdict(int);h=defaultdict(int)
for (w,p,ex),v in H.items():h[w,p]+=v*S.prod(x**i for x,i in zip(vars,ex))
for (w,p,ex),v in Q.items():
 d=ex[-1];q[w,p,d]+=v*S.prod(x**i for x,i in zip(vars[:-1],ex[:-1]))
for k,v in h.items():
 if k[0]<11:print('H',k,S.Poly(v,*vars,modulus=19).as_expr())
for k,v in q.items():
 if k[0]<=12:print('Q',k,S.Poly(v,*vars,modulus=19).as_expr())

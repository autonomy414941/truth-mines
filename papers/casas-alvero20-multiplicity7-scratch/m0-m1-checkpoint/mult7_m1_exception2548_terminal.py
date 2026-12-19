from math import comb
from ast import literal_eval
from collections import Counter
import sympy as S
u=S.symbols('u');M=2548;K=[9,11,12,13,14,15,18];C=Counter()
for line in open('mult7-m1-2548-inner.log'):
 if not line.startswith('open inner '):continue
 a0=literal_eval(line[11:])
 assert all(x is None or x==(0,) for x in a0)
 W={k:(1+u if x is not None else S.Integer(1)) for k,x in zip(K,a0)}
 A=[S.Poly(0,u,domain=S.ZZ) for _ in range(21)];A[20]=S.Poly(1,u,domain=S.ZZ)
 for k in range(18,1,-1):
  if k>=7 and not M>>(k-7)&1:continue
  w=S.Poly(W.get(k,1),u,domain=S.ZZ)
  A[k]=-sum((comb(j,k)*A[j]*w**(j-k) for j in range(k+1,21)),S.Poly(0,u,domain=S.ZZ))
 h=19+sum((j-1)*A[j] for j in range(2,19))
 E=S.Poly(0,u,domain=S.ZZ);z=S.Poly(u,u,domain=S.ZZ)
 for i in range(7,21):
  q=sum((comb(j,i)*A[j] for j in range(i,21)),S.Poly(0,u,domain=S.ZZ))
  E+=q*z**(i-7)
 if all(x is None for x in a0):assert not h.is_zero;C['center']+=1;continue
 G=S.gcd(h,E)
 while not G.nth(0):G=G.exquo(z)
 assert G.degree()==0,(a0,G)
 C['unit gcd after removing u']=C.get('unit gcd after removing u',0)+1
print(dict(C))


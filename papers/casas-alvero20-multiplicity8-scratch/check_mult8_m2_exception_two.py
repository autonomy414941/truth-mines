import sympy as S
from math import comb
z,w=S.symbols('z w')
def rows(aliases):
 A={20:S.Integer(1),19:0}
 for k in range(18,1,-1):
    b=1 if k<8 else aliases.get(k,0)
    A[k]=S.expand(-sum(comb(j,k)*A[j]*b**(j-k) for j in range(k+1,21)))
 A[1]=-sum(A.values())
 H=sum(j*a for j,a in A.items())
 f=lambda t:sum(a*t**j for j,a in A.items())
 return H,f
def saturate(f,vs):
 f=S.Poly(f,z,w)
 for t in vs:
  p=S.Poly(t,z,w)
  while not f.rem(p):f=f.exquo(p)
 return f.as_expr()
vs=[z,w,z-1,w-1,z-w]
from itertools import product
for mask,ks in [(1281,[8,16,18]),(657,[8,12,15,17]),(1297,[8,12,16,18])]:
 for word in product((1,z,w),repeat=len(ks)):
  if z not in word or w not in word or word.index(z)>word.index(w):continue
  H,f=rows(dict(zip(ks,word)))
  H,fz,fw=[saturate(q,vs) for q in [H,f(z),f(w)]]
  R=[S.resultant(H,F,w) for F in [fz,fw]]
  if not all(R):print(mask,word,'zero resultant',flush=True);continue
  R=[S.Poly(saturate(q,[z,z-1]),z) for q in R]
  out=None
  for p in (101,103,107):
   P=[S.Poly(q,z,modulus=p) for q in R]
   if all(q.degree()==r.degree() for q,r in zip(P,R)) and S.gcd(*P).degree()==0:
    out=(p,[q.degree() for q in P]);break
  print(mask,word,out,flush=True)

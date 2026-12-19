import sympy as S
from math import comb
z,w=S.symbols('z w')
def rows(aliases):
 A={20:S.Integer(1),19:0}
 for k in range(18,1,-1):
    b=1 if k<9 else aliases.get(k,0)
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
H,f=rows({16:z,18:w})
vs=[z,w,z-1,w-1,z-w]
H,fz,fw=[saturate(q,vs) for q in [H,f(z),f(w)]]
print('degrees',*[S.Poly(q,z,w).total_degree() for q in [H,fz,fw]],flush=True)
R=[S.resultant(H,F,w) for F in [fz,fw]]
R=[S.Poly(saturate(q,[z,z-1]),z) for q in R]
for p in (101,103,107):
 P=[S.Poly(q,z,modulus=p) for q in R]
 if all(q.degree()==r.degree() for q,r in zip(P,R)):
  G=S.gcd(*P); print(p,[q.degree() for q in P],G.as_expr(),flush=True)
  if G.degree()==0:break
from itertools import product
for mask,ks in [(328,[12,15,17]),(648,[12,16,18])]:
 for word in product((1,z,w),repeat=3):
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

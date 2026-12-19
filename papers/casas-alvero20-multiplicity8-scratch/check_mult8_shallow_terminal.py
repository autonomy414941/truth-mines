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
import ast,re
vs=[z,w,z-1,w-1,z-w]
for line in open('mult8-shallow-digits.log'):
 if not line.startswith('unresolved'):continue
 s,word=re.fullmatch(r'unresolved (\d+) (\([^)]*\)) .*',line.strip()).groups();s=int(s);word=ast.literal_eval(word)
 assert set(word)<={0,1,2}
 ks=[k for k in range(9,19) if s>>(k-8)&1]
 H,f=rows({k:(1,z,w)[j] for k,j in zip(ks,word)})
 H,fx,fy=[saturate(q,vs) for q in [H,f(z),f(w)]]
 R=[S.resultant(H,F,w) for F in [fx,fy]]
 assert all(R)
 R=[S.Poly(saturate(q,[z,z-1]),z) for q in R]
 for p in (101,103,107,109,113,127):
  P=[S.Poly(q,z,modulus=p) for q in R]
  if all(q.degree()==r.degree() for q,r in zip(P,R)) and S.gcd(*P).degree()==0:
   print(s,p,[q.degree() for q in P],flush=True);break
 else: print(s,'unresolved',flush=True)

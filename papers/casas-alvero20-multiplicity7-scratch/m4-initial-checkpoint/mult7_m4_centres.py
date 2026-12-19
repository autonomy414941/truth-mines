from itertools import product
from functools import lru_cache
from collections import Counter
from math import comb
import sympy as sy
from weighted_pivot import initial_forms
from mult7_fast_field import HasseDDRing as FastField
s=open('mult7_m2_b12_half_all.py').read()
exec(s[:s.index('def powr')])
Original=HasseDDRing
class Ring(Original):
 @lru_cache(3072)
 def sparse(self,a):return tuple((i//self.d,i%self.d,v) for i,v in enumerate(a) if v)
 @lru_cache(3072)
 def mul(self,a,b):
  d,e,N=self.d,self.e,self.M
  L=[[0]*(2*d-1) for _ in range(e)]
  for i,j,x in self.sparse(a):
   for k,l,y in self.sparse(b):L[(i+k)%e][j+l]+=x*y*(19*self.K if i+k>=e else 1)
  out=[]
  for v in L:
   for j in range(2*d-2,d-1,-1):
    if v[j]:
     for k,c in enumerate(self.pol[:d]):v[j-d+k]-=v[j]*c
   out.extend(x%N for x in v[:d])
  return tuple(out)
x=sy.symbols('x')
f=next((a,b,0,0,1) for a in range(1,19) for b in range(19) if sy.Poly(x**4+b*x+a,x,modulus=19).is_irreducible)
F=FastField(1,1,f);Z=(0,0,0,0);O=(1,0,0,0)
def cs(a,x=O):return F.fadd(Z,x,a)
def power(x,k):
 r=O
 while k:
  if k&1:r=F.fmul(r,x)
  x=F.fmul(x,x);k//=2
 return r
q=19**4-1;s=q;h=0
while s%2==0:h+=1;s//=2
z=next((i,1,0,0) for i in range(19) if power((i,1,0,0),q//2)!=O)
im=power(z,q//4);assert F.fmul(im,im)==cs(-1)
def sqrt(v):
 assert power(v,q//2)==O
 c=power(z,s);x=power(v,(s+1)//2);w=power(v,s);m=h
 while w!=O:
  i=next(j for j in range(1,m) if power(w,2**j)==O)
  b=power(c,2**(m-i-1));x=F.fmul(x,b);c=F.fmul(b,b);w=F.fmul(w,c);m=i
 assert F.fmul(x,x)==v
 return x
roots=[Z,O,cs(-1),im,cs(-1,im),cs(5),cs(-5),cs(5,im),cs(-5,im)]
assert all(power(r,4)==cs(1 if j<5 else 17) for j,r in enumerate(roots) if j)
print('unramified modulus',f,flush=True)
for M,g,g5 in [(367,17,0),(1455,10,0),(2255,6,12),(3183,7,0)]:
 ks=[k for k in range(7,19) if M>>(k-7)&1];n=len(ks)
 H,_=initial_forms(M,{k:i for i,k in enumerate(ks)},[1]*(n+1),8,10,7)
 A=[H.get((9,1,tuple(int(i==j) for i in range(n+1))),0) for j in range(n)]
 K=6*g%19
 sd={j:sqrt(F.fmul(cs(-K-g5,F.fadd(roots[j],O,-1)),F.finv(cs(3*g,F.fmul(roots[j],roots[j]))))) for j in (2,3,4)}
 R=Ring(16,K,f,precision=4);C=Counter()
 def lift(L):
  U0=list(dict.fromkeys(x for x in L if x is not None));d=len(U0)
  assert U0[0]==(1,0)
  W=dict(zip(ks,[None if x is None else U0.index(x) for x in L]))
  J=next((i for i,p in enumerate(U0) if p==(1,1)),None)
  R.hasse_mark=0;R.pairs=[] if J is None else [(0,J)]
  Y={i for i,(r,s) in enumerate(U0) if r in (2,3,4)}
  e=[1 if j in Y else 2 for j in range(d)]
  L0=[R.monomial(roots[r],0) for r,s in U0]
  for i in Y:
   r,s=U0[i];L0[i]=R.add(L0[i],R.monomial(cs(s,sd[r]),1))
  Eids=[i for i in range(1,d) if i!=J]
  def ev(V):
   out=R.evaluation(M,W,V,[2]*d,7);H=out[0];E=out[1:1+d];G=out[-1]
   return [H,G]+[R.add(E[j],E[0],-1) for j in Eids]+([out[-2]] if J is not None else [])
  off=[19,24]+[26]*len(Eids)+([24] if J is not None else [])
  V=L0[:];f0=ev(V)
  if any(any(R.digit(u,j)) for u,o in zip(f0,off) for j in range(o)):return 'initial-lower'
  I=[1]+[j+2 for j,i in enumerate(Eids) if i not in Y]+([len(off)-1] if J is not None else [])
  b=[R.digit(f0[j],off[j]) for j in range(len(off))]
  if any(b[0]) or any(any(b[j]) for j in set(range(1,len(b)))-set(I)):return 'initial-forcing'
  T=[i for i in range(d) if i not in Y]
  J0=[]
  for i in T:
   U=V[:];U[i]=R.add(U[i],R.monomial(O,e[i]));E=ev(U)
   J0.append([R.fadd(R.digit(E[j],off[j]),b[j],-1) for j in I])
  q,v,_=solve(R,list(map(list,zip(*J0))),[b[j] for j in I])
  assert len(q)==len(T) and v is not None
  for i,y in zip(T,v):V[i]=R.add(V[i],R.monomial(y,e[i]))
  assert all(not any(R.digit(u,j)) for u,o in zip(ev(V),off) for j in range(o+1))
  for n in range(1,10):
   h=[R.digit(u,o+n) for u,o in zip(ev(V),off)]
   N=[]
   for i in range(d):
    U=V[:];U[i]=R.add(U[i],R.monomial(O,e[i]+n))
    N.append([R.fadd(R.digit(u,o+n),v,-1) for u,o,v in zip(ev(U),off,h)])
   mat=list(map(list,zip(*N)));q,c,_=solve(R,mat,h)
   assert len(q)==d
   if c is None:return n
   V=[R.add(u,R.monomial(v,j+n)) for u,v,j in zip(V,c,e)]
   assert all(not any(R.digit(u,j)) for u,o in zip(ev(V),off) for j in range(o+n+1))
  return 'deep'
 for t in product(range(9),repeat=n-4):
  v=(1,0,0,0,*t);u=[roots[i] for i in v]
  if any(sum(c*x[j] for c,x in zip(A,u))%19 for j in range(4)):continue
  C['places']+=1
  P=[[(1,0)]]+[[None] if r==0 else [(1,0),(1,1)] if r==1 else [(r,-1),(r,1)] if r in (2,3,4) else [(r,0)] for r in v[1:]]
  for L in product(*P):
   sig=Z
   for a,z0 in zip(A,L):
    if z0 is not None and z0[0] in sd:sig=F.fadd(sig,sd[z0[0]],a*z0[1])
   if any(sig):C['half-H1']+=1;continue
   rr=lift(L);C[rr]+=1
   if isinstance(rr,str):print('interesting',M,L,rr,flush=True)
 print(M,dict(C),flush=True)

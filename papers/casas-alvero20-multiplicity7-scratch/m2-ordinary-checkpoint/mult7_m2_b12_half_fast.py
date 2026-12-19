import re,ast
from itertools import combinations
from pivot_lift_hasse_dd import HasseDDRing as Original
from functools import lru_cache
class HasseDDRing(Original):
 def __init__(self,e,K,pol,precision=20):
  super().__init__(e,K,pol,precision=2)
 @lru_cache(maxsize=4096)
 def sparse(self,a):
  return tuple((i//self.d,i%self.d,v) for i,v in enumerate(a) if v)
 @lru_cache(maxsize=4096)
 def mul(self,a,b):
  d,e,M=self.d,self.e,self.M
  layers=[[0]*(2*d-1) for _ in range(e)]
  for q,k,u in self.sparse(a):
   for r,l,v in self.sparse(b):
    j=q+r
    layers[j%e][k+l]+=u*v*(19*self.K if j>=e else 1)
  out=[]
  for row in layers:
   for j in range(2*d-2,d-1,-1):
    if row[j]:
     for k,c in enumerate(self.pol[:d]):row[j-d+k]-=row[j]*c
   out.extend(x%M for x in row[:d])
  return tuple(out)
def solve(R,M,b):
 z=R.zero[:R.d];k=0;p=[];N=[r+[R.fadd(z,w,-1)] for r,w in zip(M,b)]
 for j in range(len(M[0])):
  o=next((i for i in range(k,len(N)) if any(N[i][j])),None)
  if o is None:continue
  N[k],N[o]=N[o],N[k];u=R.finv(N[k][j]);N[k]=[R.fmul(u,v) for v in N[k]]
  for i in range(len(N)):
   if i!=k:
    q=N[i][j];N[i]=[R.fadd(a,R.fmul(q,b),-1) for a,b in zip(N[i],N[k])]
  p.append(j);k+=1
 if any(any(r[-1]) for r in N[k:]):return p,None,N
 v=[z]*len(M[0])
 for i,j in enumerate(p):v[j]=N[i][-1]
 return p,v,N
def powr(R,x,n):
 y=R.one[:R.d]
 while n:
  if n&1:y=R.fmul(y,x)
  x=R.fmul(x,x);n//=2
 return y
def lift_field(F,s,K):
 d=len(F)-1
 assert d%2
 U=HasseDDRing(1,1,F,precision=20);Z=U.zero[:d]
 r=powr(U,s,(19**d+1)//4)
 if U.fmul(r,r)==s:return HasseDDRing(20,K,F,precision=20),r,lambda v:v
 neg=U.fadd(Z,s,-1);r=powr(U,neg,(19**d+1)//4);assert U.fmul(r,r)==neg
 if d==1:
  return HasseDDRing(20,K,(1,0,1),precision=20),(0,r[0]),lambda v:(v[0],0)
 import sympy as sy
 t,x=sy.symbols('t x');P=sum(c*x**i for i,c in enumerate(F))
 G=sy.Poly(sy.resultant(P,(t-x)**2+1,x),t,modulus=19).monic()
 assert G.degree()==2*d and G.is_irreducible
 H=tuple(int(G.nth(i))%19 for i in range(2*d+1));R=HasseDDRing(20,K,H,precision=20)
 Z=R.zero[:R.d];O=R.one[:R.d];T=(0,1)+Z[2:];S1=R.fadd(R.fmul(T,T),O);S2=R.fadd(T,T)
 A=B=Z
 for c in F[::-1]:
  A,B=R.fadd(R.fmul(A,S2),B),R.fadd(R.fadd(Z,R.fmul(A,S1),-1),O,c)
 assert any(A)
 alpha=R.fadd(Z,R.fmul(B,R.finv(A)),-1);I=R.fadd(T,alpha,-1)
 assert R.fmul(I,I)==R.fadd(Z,O,-1)
 def embed(v):
  w=Z
  for x in v[::-1]:w=R.fadd(R.fmul(w,alpha),O,x)
  return w
 iso=embed(r);z=R.fmul(iso,I);assert R.fmul(z,z)==embed(s)
 return R,z,embed
def small(F,L,s):
 D=len(F)-1
 if D==1:return F,[None if x is None else ((x[0][0],),x[1]) for x in L],s
 import math
 U=HasseDDRing(1,1,F,precision=20);O=U.one[:D]
 def order(x):
  r=powr(U,x,19);d=1
  while r!=x:r=powr(U,r,19);d+=1
  return d
 v=[j[0] for j in L if j is not None]+[s]
 d=math.lcm(*(order(x) for x in v))
 if d==D:return F,L,s
 if d==1:return (0,1),[None if x is None else ((x[0][0],),x[1]) for x in L],(s[0],)
 r=next(x for x in v if order(x)==d);w=[O]
 for j in range(d):w.append(U.fmul(w[-1],r))
 def co(x):
  a=[[w[j][i] for j in range(d)]+[x[i]] for i in range(D)]
  for j in range(d):
   h=next(h for h in range(j,D) if a[h][j]);a[j],a[h]=a[h],a[j]
   t=pow(a[j][j],-1,19);a[j]=[x*t%19 for x in a[j]]
   for h in range(D):
    if h!=j:
     t=a[h][j];a[h]=[(x-t*y)%19 for x,y in zip(a[h],a[j])]
  assert all(not x[-1] for x in a[d:])
  return tuple(x[-1] for x in a[:d])
 G=tuple(-x%19 for x in co(w[d]))+(1,)
 return G,[None if x is None else (co(x[0]),x[1]) for x in L],co(s)
import sys
for il,l in enumerate(open('mult7-m2-b12-all-open.log')):
 if il<int(sys.argv[1]):continue
 if not l.startswith('open '):continue
 m,K,F,L,c=re.match(r'open (\d+) (\d+) (\([^)]*\)) (\[.*\]) (.*)',l).groups();m=int(m);K=int(K);F=ast.literal_eval(F);L=ast.literal_eval(L);c=ast.literal_eval(c)
 if not isinstance(c,tuple) or c[0]!='half-next':print('not handled',m,F,L,c,flush=True);continue
 s0=c[2]
 F,L,s0=small(F,L,s0)
 R,z0,embed=lift_field(F,s0,K);O=R.one[:R.d];Z=R.zero[:R.d]
 U=list(dict.fromkeys(x for x in L if x is not None));n=len(U);rr=[embed(x[0]) for x in U]
 ks=[k for k in range(7,19) if m>>(k-7)&1];W=dict(zip(ks,[U.index(x) if x is not None else None for x in L]))
 R.hasse_mark=W[7];R.pairs=[(i,j) for i,j in combinations(range(n),2) if rr[i]==rr[j]]
 off=[22]+[24]*len(U)+[22]*(1+len(R.pairs))
 V=[R.monomial(x,0) for x in rr]
 def val(V,j):return [R.digit(y,p+j) for y,p in zip(R.evaluation(m,W,V,[2]*n,7),off)]
 def add(V,a,j):return [R.add(x,R.monomial(y,j)) for x,y in zip(V,a)]
 E=[[O if i==j else Z for j in range(n)] for i in range(n)]
 b=val(V,2)
 M=list(map(list,zip(*[[R.fadd(x,y,-1) for x,y in zip(val(add(V,e,2),2),b)] for e in E])))
 p,C,A=solve(R,M,[Z]*len(b));assert len(p)==n-1
 f=next(iter(set(range(n))-set(p)));k=[Z]*n;k[f]=O
 for i,j in enumerate(p):k[j]=R.fadd(Z,A[i][f],-1)
 V=add(V,[R.fmul(z0,u) for u in k],1);p,C,A=solve(R,M,val(V,2));assert C is not None;V=add(V,C,2)
 stop=None
 for j in range(3,11):
  d=val(V,j);y=val(add(V,k,j-1),j)
  N=[r+[R.fadd(a,b,-1)] for r,a,b in zip(M,y,d)]
  p,C,A=solve(R,N,d)
  if C is None:stop=(j,'rejected');break
  if len(p)<n:stop=(j,'rank',len(p));break
  V=add(add(V,C[:-1],j),[R.fmul(C[-1],u) for u in k],j-1)
  assert all(not any(u) for t in range(j+1) for u in val(V,t))
 print(m,K,[x[0][0] if x is not None else None for x in L],s0,stop,flush=True)

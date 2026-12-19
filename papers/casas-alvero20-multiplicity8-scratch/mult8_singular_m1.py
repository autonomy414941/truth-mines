from weighted_pivot import initial_forms
from functools import lru_cache
from math import prod
import sympy as S
@lru_cache(None)
def forms(s,W,n,pairs):
 X=S.symbols(f'x:{n+1}');Y=X[:-1];t=X[-1];k=S.symbols('k')
 H,E=initial_forms(s,dict(W),[1]*(n+1),10,12,8)
 def form(F,w):
  return S.Poly(sum(i*k**p*S.prod(x**j for x,j in zip(X,m)) for (w0,p,m),i in F.items() if w0==w),*X,k,modulus=19).as_expr()
 def eq(i):
  e=form(E,11+i);q=[form(H,11+i)]+[e.subs(t,y) for y in Y]
  for a,b in pairs:q.append(S.cancel((q[a+1]-q[b+1])/(Y[a]-Y[b])))
  return q
 F,G=eq(0),eq(1)
 def P(f):return S.Poly(f,*Y,k,modulus=19).terms()
 A=[[P(S.diff(j,x)) for x in Y] for j in F]
 D=[P(j) for j in G]
 B=[[[P(S.diff(j,x,y)) for y in Y] for x in Y] for j in F]
 return A,D,B
def compare(R,s,W,roots):
 n=len(roots);one=R.one[:R.d];zero=(0,)*R.d;rc=lambda i:(i%19,)+(0,)*(R.d-1)
 A,D,B=forms(s,tuple(sorted(W.items())),n,tuple(R.pairs))
 V=roots+[rc(pow(R.K,-1,19))]
 vp=[[one] for q in V]
 for j,q in enumerate(V):
  for _ in range(13):vp[j].append(R.fmul(vp[j][-1],q))
 def ev(P):
  out=zero
  for ex,u in P:
   if not u:continue
   z=rc(int(u))
   for j,i in enumerate(ex):
    if i:z=R.fmul(z,vp[j][i])
   out=R.fadd(out,z)
  return out
 M=[[ev(q) for q in p] for p in A];C=[ev(q) for q in D]
 def elim(A,n):
  A=[x[:] for x in A];I=[];r=0
  for j in range(n):
   i=next((t for t in range(r,len(A)) if any(A[t][j])),None)
   if i is None:continue
   A[i],A[r]=A[r],A[i]
   inv=R.finv(A[r][j]);A[r]=[R.fmul(x,inv) for x in A[r]]
   for i in range(len(A)):
    if i==r or not any(A[i][j]):continue
    x=A[i][j];A[i]=[R.fadd(y,R.fmul(x,z),-1) for y,z in zip(A[i],A[r])]
   I.append(j);r+=1
  return I,A
 I,Z=elim(M,n)
 if len(I)!=n-1:return 'rank'+str(len(I))
 p=next(j for j in range(n) if j not in I)
 u=[zero]*n;u[p]=one
 for i,j in enumerate(I):u[j]=R.fadd(zero,Z[i][p],-1)
 rows=[]
 for H in B:
  t=zero
  for i,j in product(range(n),repeat=2):
   if any(u[i]) and any(u[j]):
    t=R.fadd(t,R.fmul(R.fmul(u[i],u[j]),ev(H[i][j])))
  rows.append(R.fmul(t,rc(10)))
 r,_=elim([list(m)+[b] for m,b in zip(M,rows)],n+1)
 r1,_=elim([list(m)+[b,c] for m,b,c in zip(M,rows,C)],n+2)
 if len(r)==n and len(r1)==n+1:return 'half-reject'
 if len(r)==len(r1)==n:
  ext=[row+[one if i==j else zero for j in range(len(M))] for i,row in enumerate(M)]
  _,V0=elim(ext,n)
  L=[row[n:] for row in V0[n-1:]]
  def dot(x,y):
   z=zero
   for a,b in zip(x,y):z=R.fadd(z,R.fmul(a,b))
   return z
  i=next(i for i,w in enumerate(L) if any(dot(w,rows)))
  lam=R.fmul(R.finv(dot(L[i],rows)),R.fadd(zero,dot(L[i],C),-1))
  if any(lam): return halflift(R,s,W,roots,u,lam,L)
 return f'open:{len(I)},{len(r)},{len(r1)}'
from itertools import product

from pivot_lift import Ring
from pivot_lift_dd import DDRing
class HalfRing(DDRing):
 def evaluation(self,mask,w,scaled,weights,pivot):
  eta=self.monomial(self.one[:self.d],1)
  XX=[self.add(self.monomial(x,0),self.mul(eta,u)) for x,u in zip(self.bas,scaled)]
  T=super().evaluation(mask,w,XX,[2]*len(XX),pivot)
  B=max(self.old)
  N=[self.mul(self.monomial(self.one[:self.d],B-h),f) for h,f in zip(self.old,T)]
  for w0 in self.left:
   p=self.zero
   for a,b in zip(w0,N):p=self.add(p,self.mul(self.monomial(a,0),b))
   T.append(p)
  return T
def halflift(R,s,W,roots,u,lam,L):
 def constant(v):return not any(v[1:])
 allv=list(roots)+list(u)+[x for v in L for x in v]+[lam]
 if all(map(constant,allv)):
  v=lam[0];p0=next((i for i in range(19) if i*i%19==v),None)
  poly=(0,1) if p0 is not None else (-v,0,1)
  cv=lambda z:(z[0],)+(0,)*(len(poly)-2)
  t=(p0,) if p0 is not None else (0,1)
 else:
  poly=R.pol
  cv=lambda z:z
  t=R.one[:R.d];x=lam;k=(19**R.d+1)//4
  while k:
   if k&1:t=R.fmul(t,x)
   x=R.fmul(x,x);k//=2
  if R.fmul(t,t)!=lam:
   d=R.d
   assert d==7
   if not constant(lam):
    col=[R.one[:d]]
    for i in range(d):col.append(R.fmul(col[-1],lam))
    A=S.Matrix.hstack(*[S.Matrix(x) for x in col[:-1]]).inv_mod(19)
    C=-A*S.Matrix(col[-1]);poly=tuple((int(C[i//2])%19 if i%2==0 else 0) for i in range(d*2))+(1,)
    def cv(z):
     c=A*S.Matrix(z)
     return tuple((int(c[i//2])%19 if i%2==0 else 0) for i in range(d*2))
    t=(0,1)+(0,)*(2*d-2)
   else:
    x,y=S.symbols('x y')
    P=S.Poly(S.resultant(sum(v*x**i for i,v in enumerate(R.pol)),(y-x)**2-lam[0],x),y,modulus=19).monic()
    poly=tuple(int(P.nth(i)) for i in range(2*d+1))
    F=Ring(1,1,poly)
    g=(0,1)+(0,)*(2*d-2);q=19**d;z=F.one[:2*d];b=g
    while q:
     if q&1:z=F.fmul(z,b)
     q//=2;b=F.fmul(b,b)
    z=tuple(10*v%19 for v in F.fadd(z,g));t=F.fadd(g,z,-1)
    powers=[F.one[:2*d]]
    for i in range(d-1):powers.append(F.fmul(powers[-1],z))
    def cv(x):return tuple(sum(j*b[k] for j,b in zip(x,powers))%19 for k in range(2*d))
   F=Ring(1,1,poly);assert F.fmul(t,t)==cv(lam)

 B=HalfRing(20,R.K,poly)
 B.bas=list(map(cv,roots));B.left=[list(map(cv,l)) for l in L];B.pairs=R.pairs
 n=len(roots);B.old=[22]+[22]*n+[20]*len(R.pairs)
 offsets=[v+1 for v in B.old]+[max(B.old)+2]*len(L)
 for sig in (1,-1):
  V=[B.fmul(cv(x),tuple(sig*q%19 for q in t)) for x in u]
  try:r=B.reject(s,W,[1]*n,V,offsets,5,8)
  except StopIteration:return 'half-rank-open'
  except AssertionError:return 'half-offset-open'
  if not r:return 'half-digit-open'
 return 'second-half-reject'

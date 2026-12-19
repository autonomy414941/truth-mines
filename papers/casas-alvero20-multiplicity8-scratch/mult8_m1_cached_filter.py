from weighted_pivot import initial_forms,show
from functools import lru_cache
@lru_cache(100000)
def cachemul(pol,x,y):
 d=len(pol)-1
 b=[0]*(2*d-1)
 for i,a in enumerate(x):
  for j,c in enumerate(y):b[i+j]+=a*c
 for k in range(2*d-2,d-1,-1):
  if b[k]%19:
   for j in range(d):b[k-d+j]-=b[k]*pol[j]
 return tuple(x%19 for x in b[:d])
@lru_cache(20000)
def cacheinv(pol,x):
 d=len(pol)-1;rc=lambda a:(a%19,)+(0,)*(d-1)
 n=19**d-2;v=rc(1)
 while n:
  if n&1:v=cachemul(pol,v,x)
  n//=2;x=cachemul(pol,x,x)
 return v
@lru_cache(None)
def initial(s,ks):
 return initial_forms(s,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),10,12,8)
def filter1(R,s,ks,tt,U,vs):
 n=len(U);d=R.d;z=(0,)*d
 rc=lambda a:(a%19,)+(0,)*(d-1)
 # A short polynomial quotient multiplication for the unramified residue field.
 mul=lambda x,y:cachemul(R.pol,x,y)
 inv=lambda x:cacheinv(R.pol,x)
 X=[vs[i if i<11 else 3] for i in tt]
 roots=[vs[i if i<11 else 3] for i in U]
 H,E=initial(s,tuple(ks))
 Kinv={i:pow(R.K,-i,19) for i in (0,1,2)}
 def pwr(x,i):
  v=rc(1)
  for _ in range(i):v=mul(v,x)
  return v
 Xp=[[pwr(x,i) for i in range(4)] for x in X]
 pre=[]
 for (w,p,ex),j in E.items():
  if w!=12:continue
  a=rc(j*Kinv[p])
  for v,i in zip(Xp,ex):
   if i:a=mul(a,v[i])
  pre.append((ex[-1],a))
 def tail(y,der=0):
  v=z
  for i,a in pre:
   if i<der:continue
   v=R.fadd(v,mul(a,pwr(y,i-der)),i if der else 1)
  return v
 D0=z
 for (w,p,ex),j in H.items():
  if w!=12:continue
  a=rc(j*Kinv[p])
  for v,i in zip(Xp,ex):
   if i:a=mul(a,v[i])
  D0=R.fadd(D0,a)
 h=[z]*n
 for ex,a in show(H,11).items():
  i=next(i for i,j in enumerate(ex) if j)
  if tt[i]:h[U.index(tt[i])]=R.fadd(h[U.index(tt[i])],rc(a*Kinv[1]))
 J=[h];D=[D0];AA=U.index(1)
 for i,y in enumerate(roots):
  M=[z]*n;M[AA]=rc(6);M[i]=R.fadd(M[i],R.fadd(rc(12),pwr(y,10),11))
  J.append(M);D.append(tail(y))
 if 11 in U:
  pairs=(U.index(3),U.index(11));M=[z]*n
  for i in pairs:M[i]=R.fadd(z,pwr(roots[i],9),55)
  J.append(M);D.append(tail(roots[pairs[0]],1))
 else:pairs=None
 def elim(A,n):
  A=[x[:] for x in A];I=[];r=0
  for j in range(n):
   i=next((t for t in range(r,len(A)) if any(A[t][j])),None)
   if i is None:continue
   A[i],A[r]=A[r],A[i]
   q=inv(A[r][j]);A[r]=[mul(x,q) for x in A[r]]
   for i in range(len(A)):
    if i==r or not any(A[i][j]):continue
    x=A[i][j];A[i]=[R.fadd(y,mul(x,z),-1) for y,z in zip(A[i],A[r])]
   I.append(j);r+=1
  return I,A
 I,A=elim([row+[b] for row,b in zip(J,D)],n)
 if len(I)==n:return '1' if any(any(q[-1]) for q in A[n:]) else None
 if len(I)!=n-1:return None
 i=next(i for i in range(n) if i not in I);u=[z]*n;u[i]=rc(1)
 for j,k in enumerate(I):u[k]=R.fadd(z,A[j][i],-1)
 T=[z]+[mul(R.fadd(z,pwr(y,9),55),mul(r,r)) for y,r in zip(roots,u)]
 if pairs:
  a,b=pairs;N=R.fadd(R.fadd(mul(u[a],u[a]),mul(u[a],u[b])),mul(u[b],u[b]))
  T.append(mul(R.fadd(z,pwr(roots[a],8),165),N))
 I1,A=elim([r+[b,c] for r,b,c in zip(J,T,D)],n+1)
 if len(I1)==n and any(any(r[-1]) for r in A[len(I1):]):return 'half-reject'
 return None

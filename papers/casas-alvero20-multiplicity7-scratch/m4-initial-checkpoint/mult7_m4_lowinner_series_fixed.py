from itertools import product
from collections import Counter
from weighted_pivot import initial_forms
from mult7_fast_field import HasseDDRing
R=HasseDDRing(1,1,(1,0,1));Z=(0,0);O=(1,0)
T=HasseDDRing(1,1,(16,9,9,1));Z3=(0,0,0);O3=(1,0,0)
def pw(R,r,n,o):
 a=o
 while n:
  if n&1:a=R.fmul(a,r)
  r=R.fmul(r,r);n//=2
 return a
ro=[Z,O]+[r for r in product(range(19),repeat=2) if r not in (Z,O) and pw(R,r,8,O)==O]
assert len(ro)==9
ri3=[Z3,O3,(0,1,0)]
ri3+=[pw(T,ri3[-1],19,O3),pw(T,ri3[-1],19**2,O3)]
@__import__('functools').lru_cache(None)
def series(r,typ):
 if r==Z:return [Z]*8
 V=[r]+[Z]*7
 def mul(a,b,k):
  S=[Z]*(k+1)
  for i in range(min(k+1,len(a))):
   for j in range(min(k+1-i,len(b))):S[i+j]=R.fadd(S[i+j],R.fmul(a[i],b[j]))
  return S
 def p(n,k):
  z=[O]
  for j in range(n):z=mul(z,V,k)
  return z+[Z]*(k+1-len(z))
 I=R.finv(R.fadd(Z,p(3,0)[0],-8))
 coeffs=(-11,0,7,3) if typ==2 else (0,2,0,-3)
 for k in range(1,8):
  b=R.fadd(p(4,k)[k],p(12,k)[k],-1)
  for j,c in enumerate(coeffs,1):
   if j<=k and c:b=R.fadd(b,p(4-j,k-j)[k-j],c)
  V[k]=R.fadd(Z,R.fmul(I,b),-1)
 return V
for M,g,g5 in [(367,17,0),(1455,10,0),(2255,6,12),(3183,7,0)]:
 ks=[k for k in range(7,19) if M>>(k-7)&1];n=len(ks)
 H,E=initial_forms(M,{k:i for i,k in enumerate(ks)},[1]*(n+1),8,10,7)
 alpha=[H.get((9,1,tuple(int(i==j) for i in range(n+1))),0) for j in range(n)]
 P2=[]
 for (w,t,I),c in H.items():
  if w==10:
   assert t==1 and not I[-1] and sum(I)==2
   P2.append((c,[i for i,n0 in enumerate(I) for _ in range(n0)]))
 C=Counter();samples=[]
 for p in product(range(9),repeat=n-4):
  if next((i for i in p if i),1)!=1:continue
  rr=[Z]*4+[ro[i] for i in p]
  if any(sum(c*r[j] for c,r in zip(alpha,rr))%19 for j in (0,1)):continue
  S0=Z
  for c,(i,j) in P2:S0=R.fadd(S0,R.fmul(rr[i],rr[j]),c)
  for c,r in zip(alpha,rr):
   S0=R.fadd(S0,R.fmul(r,r),c*(g5-g)*pow(8*g,-1,19))
  sum_outer=sum(c for c,r in zip(alpha,rr) if r!=Z)
  reciprocals=Z
  for c,r in zip(alpha,rr):
   if r!=Z:reciprocals=R.fadd(reciprocals,R.finv(r),c)
  Ji=[j for j in range(4,n) if rr[j]==Z]
  C['outer']+=1
  for typ in (1,2):
   Ri=[(i,0,0) for i in (0,1,18,4,15)] if typ==1 else ri3
   off=0 if typ==1 else (alpha[3]+sum_outer)%19
   for inn in product(Ri,repeat=len(Ji)):
    w=(off,0,0)
    for j,x in zip(Ji,inn):w=T.fadd(w,x,alpha[j])
    C[(typ,'profiles')]+=1
    if any(w):continue
    C[(typ,'first-pass (<1)')]+=1
    if not any(reciprocals):C[(typ,'two-pass (<1/2)')]+=1
    k0=None
    for k in range(2,7):
     if any(sum(c*series(r,typ)[k][j] for c,r in zip(alpha,rr))%19 for j in (0,1)):k0=k;break
    if k0 is not None:
     C[(typ,'first remaining outer coefficient',k0)]+=1
    else:
     C[(typ,'outer coefficients all zero through 6')]+=1
     if not any(S0):C[(typ,'and first t term zero')]+=1
     if M==2255:
      a7zs=(5,10) if typ==1 else (15,)
      q7=tuple(sum(c*series(r,typ)[7][j] for c,r in zip(alpha,rr))%19 for j in (0,1))
      for a7 in a7zs:
       if not any(R.fadd(S0,q7,a7)):
        C[(typ,'1/7-survives',a7)]+=1
        print('survive2255',typ,a7,p,inn,flush=True)
    if not any(S0):C[(typ,'allow (1/2,1)')]+=1
    if not any(reciprocals) and not any(S0) and len(samples)<8:samples.append((typ,p,inn))
 print(M,dict(C),samples,flush=True)

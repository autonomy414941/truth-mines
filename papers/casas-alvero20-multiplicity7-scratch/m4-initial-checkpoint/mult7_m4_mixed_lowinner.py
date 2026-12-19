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
for M,g,g5 in [(1455,10,0),(3183,7,0)]:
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
  if not any(p):continue
  if M==3183 and p[0]:continue # nonzero high quadratic source excludes rho=1/4; H1 t source excludes other scales
  C['outer']+=1
  for typ in (1,2):
   Ri=[(i,0,0) for i in (0,1,18,4,15)] if typ==1 else ri3
   off=0 if typ==1 else (alpha[3]+sum_outer)%19
   for inn in product(Ri,repeat=len(Ji)):
    w=(off,0,0)
    for j,x in zip(Ji,inn):w=T.fadd(w,x,alpha[j])
    if M==1455:
     if typ==2 and not any(w):
      kk=lambda k:tuple(sum(c*series(r,typ)[k][j] for c,r in zip(alpha,rr))%19 for j in (0,1))
      if not any(kk(2)):
       for z in product(range(19),repeat=2):
        if R.fmul(z,z)!=(12,0):continue
        if not any(R.fadd(S0,R.fmul(z,kk(3)))):
         print('1455 boundary 1/6',p,inn,z,flush=True);C['1/6']+=1
     # rho=1/4: the nonzero high-only part of the G5 quadratic fixes A=a/t².
     S5=R.fmul(R.fadd(rr[6],rr[7]),rr[4]);S5=R.fadd(Z,S5,7)
     if not any(S5) or w[1:]!=(0,0):continue
     A=R.fadd(Z,S5,(-7 if typ==1 else -2*pow(13,-1,19)))
     if any(R.fadd(S0,A,w[0])):continue
     for csign in ((1,18) if typ==1 else (0,)):
      print('1455 boundary 1/4',typ,csign,p,inn,A,flush=True);C['1/4']+=1
    else:
     if not any(w):continue
     if typ==1 and w[1:]!=(0,0):raise Exception(w)
     # S0 = 17 in F19 for the sole outer mark x17.
     A=T.fmul(((-17)%19,0,0),T.finv(w))
     for cc in ((1,18) if typ==1 else (0,)):
      vals=[A,(0,0,0) if typ==1 else A,T.fadd((0,0,0),A,cc),(0,0,0) if typ==1 else A]
      J=iter(inn)
      for r in p:vals.append((1,0,0) if r else T.fmul(A,next(J)))
      if typ==1:co=(7 if cc==1 else 14,3,13 if cc==1 else 6)
      else:co=(2,8,6)
      WW=[1 if k==17 else 2 for k in ks]
      _,E2=initial_forms(M,{k:i for i,k in enumerate(ks)},WW+[2],8,22,7)
      def Q(j,w0):
       z=(0,0,0)
       for (W,t,ex),c in E2.items():
        if W==w0 and t==1 and ex[-1]==j:
         y=O3
         for x,h in zip(vals,ex):y=T.fmul(y,pw(T,x,h,O3))
         z=T.fadd(z,y,c)
       return z
      if any(Q(5,21)):continue
      h=T.fmul(A,Q(5,22));h=T.fadd((0,0,0),h,co[0])
      h=T.fadd(h,T.fmul(pw(T,A,2,O3),Q(6,22)),co[1]);h=T.fadd(h,T.fmul(pw(T,A,3,O3),Q(7,22)),co[2])
      if not any(h):print('3183 boundary 1/4',typ,cc,p,inn,A,flush=True);C['1/4']+=1
 print(M,dict(C),samples,flush=True)

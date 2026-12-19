from itertools import product
from functools import lru_cache
from collections import Counter
from weighted_pivot import initial_forms
from mult7_fast_field import HasseDDRing as FastField
s=open('mult7_m2_b12_half_all.py').read()
exec(s[:s.index('def powr')])
# Exact arithmetic modulo 19^4; only 0-3 initial half steps are needed if the chart rejects.
Original=HasseDDRing
src=open('mult7_m4_centres.py').read()
exec(src[src.index('class Ring('):src.index('x=sy.symbols')])
f=open('mult7-m4-c1d10-fields20.out')
d,*mod=map(int,next(f).split());Z=(0,)*d;O=(1,*Z[1:]);F=FastField(1,1,mod)
def sc(c,x=O):return F.fadd(Z,x,c)
def powr(x,k):
 r=O
 while k:
  if k&1:r=F.fmul(r,x)
  x=F.fmul(x,x);k//=2
 return r
q=19**d-1;s=q;n2=0
while s%2==0:n2+=1;s//=2
z=next((i,1,*Z[2:]) for i in range(19) if powr((i,1,*Z[2:]),q//2)!=O)
def sqrt(v):
 assert powr(v,q//2)==O
 a=powr(z,s);x=powr(v,(s+1)//2);b=powr(v,s);m=n2
 while b!=O:
  i=next(j for j in range(1,m) if powr(b,2**j)==O)
  w=powr(a,2**(m-i-1));x=F.fmul(x,w);a=F.fmul(w,w);b=F.fmul(b,a);m=i
 assert F.fmul(x,x)==v
 return x
D=sc(10)
roots=[Z,O,D]+[x for l in f if (x:=tuple(map(int,l.split()))) not in (O,D)]
M=1455;g=10;ks=[7,8,9,10,12,14,15,17]
H,E=initial_forms(M,{k:i for i,k in enumerate(ks)},[1]*9,8,13,7)
def ev(P,w,j,r):
 q=Z
 for (W,t,A),c in P.items():
  if t==1 and W==w and A[-1]==j:
   u=O
   for x,k in zip(r,A):u=F.fmul(u,powr(x,k))
   q=F.fadd(q,u,c)
 return q
def vel(x):
 D0=F.fadd(F.fadd(sc(12*14,powr(x,11)),powr(x,3),4),powr(x,2),12)
 S0=F.fadd(F.fadd(sc(-4,powr(x,12)),powr(x,3),-11),powr(x,2),15)
 return F.fadd(sc(2,x),sc(-1,F.fmul(S0,F.finv(D0))))
R=Ring(16,7,tuple(mod),precision=4);C=Counter()
for mid in roots:
 r=[Z,Z,O,D,Z,mid,Z,O]
 s4=ev(E,13,4,r);g5=ev(E,13,5,r);K=sc(14*g)
 q31=F.fadd(sc(-11*10,s4),g5,-66*10**2)
 q21=F.fadd(F.fadd(sc(-10,q31),s4,-55),g5,-220)
 def Y(t):
  return F.fadd(F.fadd(F.fadd(F.fadd(F.fmul(K,powr(t,13)),F.fmul(q21,powr(t,2))),F.fmul(q31,powr(t,3))),F.fmul(s4,powr(t,4))),F.fmul(g5,powr(t,5)))
 S=F.fadd(Y(D),Y(O),-pow(10,12,19));W=sqrt(S)
 for mi in ([None,(0,1),(0,8),(0,11)] if mid==Z else [(roots.index(mid),None)]):
  L=[(0,11),(0,11),(1,None),(2,None),(0,8),mi,(0,1),(1,None)]
  U=list(dict.fromkeys(v for v in L if v is not None));Wmap=dict(zip(ks,[None if v is None else U.index(v) for v in L]))
  ia,ic,id=[Wmap[k] for k in (7,9,10)]
  R.hasse_mark=ia;R.pairs=[]
  V=[]
  for i,j in U:
   y=sc(j,W) if i==0 else F.fmul(vel(roots[i]),W)
   V.append(R.add(R.monomial(roots[i],0),R.monomial(y,1)))
  other=[j for j in range(len(U)) if j not in (ic,id)]
  off=[19,24,25,26]+[27 if U[j][0]==0 else 25 for j in other]
  def eq(V):
   H,*B,N=R.evaluation(M,Wmap,V,[2]*len(U),7)
   return [H,N,B[ic],R.add(B[id],B[ic],-7)]+[B[j] for j in other]
  init=[[(h,R.digit(y,h)) for h in range(a+1) if any(R.digit(y,h))] for y,a in zip(eq(V),off)]
  if any(init):C['initial']+=1;print('initial',roots.index(mid),mi,init,flush=True);continue
  for h in range(1,8):
   b=[R.digit(y,a+h) for y,a in zip(eq(V),off)]
   P=[]
   for j in range(len(U)):
    Q=V[:];Q[j]=R.add(Q[j],R.monomial(O,h+1))
    P.append([R.fadd(R.digit(y,a+h),v,-1) for y,a,v in zip(eq(Q),off,b)])
   piv,c,_=solve(R,list(map(list,zip(*P))),b)
   if len(piv)<len(U):print('rank',roots.index(mid),mi,h,len(piv),len(U),flush=True);C['rank']+=1;break
   if c is None:print('reject',roots.index(mid),mi,h,flush=True);C[h]+=1;break
   V=[R.add(x,R.monomial(y,h+1)) for x,y in zip(V,c)]
   assert all(not any(R.digit(y,a+h)) for y,a in zip(eq(V),off))
  else:C['deep']+=1;print('DEEP',roots.index(mid),mi,flush=True)
print(dict(C),flush=True)

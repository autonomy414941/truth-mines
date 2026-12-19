import sympy as S
from math import comb
from itertools import combinations
from collections import Counter
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace(' assert any(s)',' if not any(s):return ("integer-corner", tuple(free))'))
t=S.symbols('t');s=287;ks=[k for k in range(8,19) if s>>(k-8)&1]
coef=[0]*20
for i in range(18,1,-1):
 if i<8 or i in ks:coef[i]=(-comb(20,i)//19-sum(comb(k,i)*coef[k] for k in range(i+1,19)))%19
g5=(comb(20,13)//19+sum(comb(k,13)*coef[k] for k in range(13,19)))%19
A0=[(7,1,7,1,1),(8,1,8,8,1),(16,0,17,1,1),(0,0,0,1,0),(0,0,1,1,0),(0,0,1,5,0),(1,1,0,2,0),(1,1,0,17,0),(1,1,2,0,0),(1,2,0,2,0),(1,2,0,17,0),(1,17,0,2,0),(1,17,0,17,0),(1,18,0,2,0),(1,18,0,17,0)]
for A in A0:
 q=[0]*5+[1]
 for i in reversed(range(5)):q[i]=-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,6))%19
 a=next(x for x in A if x)
 l=-sum(v*pow(a,i,19) for i,v in enumerate(q))*pow(a,7,19)%19
 E=S.Poly(l*t**11+sum(v*t**i for i,v in enumerate(q)),t,modulus=19)
 assert l and all(not j or not E.eval(j) for j in A)
 B=[*A,A[-1]];R=HasseDDRing(6,l*g5%19)
 opts={}
 for b in set(B):
  p=E;n=0
  while not p.is_zero and not p.eval(b):p=p.diff();n+=1
  opts[b]=n
 def go(i,used,L):
  if i==len(B):yield L;return
  a=B[i]
  if not a and i:yield from go(i+1,used,L+[None])
  k=used.get(a,0)
  for j in range(min(opts[a],k+1)):yield from go(i+1,{**used,a:max(k,j+1)},L+[(a,j)])
 ans=Counter()
 for L in go(0,{},[]):
  U=list(dict.fromkeys(h for h in L if h is not None));W={k:(U.index(j) if j is not None else None) for k,j in zip(ks,L)}
  if len(U)<=1:continue
  if len(U)==2 and L[0]!=L[1] and all(x==L[1] for x in L[1:]):continue
  R.hasse_mark=W[8];rr=[(u,) for u,j in U]
  R.pairs=[(i,j) for i,j in combinations(range(len(rr)),2) if rr[i]==rr[j]]
  off=[7]+[11]*len(U)+[10]*(len(R.pairs)+1)
  k=rk(R,s,W,[1]*len(U),rr,off,5,8)
  if k=='not-singular':k=R.reject(s,W,[1]*len(U),rr,off,5,8)
  ans[str(k if (k==(1,2) or not isinstance(k,tuple) or not isinstance(k[0],int) or not isinstance(k[1],tuple)) else k[0])]+=1
  if not (isinstance(k,tuple) and (isinstance(k[0],int) and isinstance(k[1],tuple) or k==(1,2) or k[0]=='half-next' and k[1]==2)):
   print('open',A,L,k,flush=True)
 print('summary',A,dict(ans),flush=True)

from math import comb
from collections import Counter
from functools import lru_cache
from weighted_pivot import initial_forms
p=lambda n:n%19
with open('mult7-m2-balg-0-fields.out') as f:
 d,N,*x=map(int,next(f).split());F=tuple(x[:d+1]);B=tuple(x[d+1:]);Z=(0,)*d;O=(1,*Z[1:]);V=[tuple(t[1:]) for l in f if (t:=list(map(int,l.split())))]
R=[Z,O,B]+[x for x in V if x not in (O,B)]
B0=12
@lru_cache(None)
def setup(M,ks,G):
 n=len(ks);Rmap={k:j for j,k in enumerate(ks)}
 H,E=initial_forms(M,Rmap,[1]*(n+1),10,13,7)
 alpha=[H.get((11,1,tuple(int(i==j) for i in range(n+1))),0) for j in range(n)]
 e2=[E.get((13,1,tuple(2 if i==n else int(i==j) for i in range(n+1))),0) for j in range(n)]
 A=[0]*20
 for k in range(18,1,-1):
  if k<7 or M>>(k-7)&1:A[k]=(-comb(20,k)//19-sum(comb(j,k)*A[j] for j in range(k+1,19)))%19
 g3=p(comb(20,10)//19+sum(comb(j,10)*A[j] for j in range(10,19)))
 def P1(x,S):return p(S*(x*x-9*B0*x)+g3*(x**3-7*B0*B0*x)+G*x**13)
 def sub(S):
  H1=p((35-63*B0)*S+(5-49*B0*B0)*g3-G)
  V1=p(P1(B0,S)-P1(1,S))
  Da=p((12+2-9*B0)*G)
  Ea=-Da%19;Eb=p((12*B0**11+2*B0-9*B0-9*(B0-1))*G)
  Ha=p((35-11)*G);Hb=p(-63*G);det=p(Ha*Eb-Hb*Ea)
  assert det
  da=p((-H1*Eb+Hb*V1)*pow(det,-1,19))
  db=p((-Ha*V1+Ea*H1)*pow(det,-1,19))
  # E_c-E_a at the first digit after solving the simple anchors:
  return p(P1(2,S)-P1(1,S)-Da*da-9*G*db)
 v0=sub(0);v1=p(sub(1)-v0)
 return alpha,e2,v0,v1
C=Counter()
for l in open('mult7-m2-balg-0-native.out'):
 M,q,G,n,*v=map(int,l.split());ks=tuple(v[:n]);T=[R[i] for i in v[n:]]
 X=[j for j,a in enumerate(T) if a==(2,*Z[1:])]
 if not X:continue
 alpha,q2,v0,v1=setup(M,ks,G)
 vals=tuple((sum(a*x[j] for a,x in zip(q2,T))*v1+(v0 if j==0 else 0))%19 for j in range(d))
 feas=[]
 if not any(vals):C['zero-source']+=1;print(0,l,end='');continue
 A=[alpha[j] for j in X];K=sum(A)%19
 if not K or any(2*sum(a for j,a in enumerate(A) if m>>j&1)%19==K for m in range(1,(1<<len(A))-1)):
  C['half-possible']+=1;print(1,l,end='')
 else:C['excluded']+=1
print(dict(C),file=__import__('sys').stderr)

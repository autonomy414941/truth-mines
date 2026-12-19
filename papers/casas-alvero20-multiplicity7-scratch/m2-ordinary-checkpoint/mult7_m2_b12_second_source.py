from math import comb
from collections import Counter
from functools import lru_cache
from weighted_pivot import initial_forms
from pivot_lift_hasse_dd import HasseDDRing
p=lambda n:n%19
with open('mult7-m2-balg-0-fields.out') as f:
 d,N,*x=map(int,next(f).split());F=tuple(x[:d+1]);B=tuple(x[d+1:]);Z=(0,)*d;O=(1,*Z[1:]);V=[tuple(t[1:]) for l in f if (t:=list(map(int,l.split())))]
R=[Z,O,B]+[x for x in V if x not in (O,B)]
U=HasseDDRing(1,1,F,precision=20)
c0=R.index((2,*Z[1:]))
def sc(a,n):return U.fadd(Z,a,n)
def pw(x,n):
 y=O
 while n:
  if n&1:y=U.fmul(y,x)
  x=U.fmul(x,x);n//=2
 return y
p11=[pw(r,11) for r in R];p12=[U.fmul(x,y) for x,y in zip(p11,R)];p13=[U.fmul(x,y) for x,y in zip(p12,R)]
rr=[[(U.fmul(x,y)) for y in R] for x in R]
B0=12
@lru_cache(None)
def setup(M,ks,G):
 n=len(ks);Rmap={k:j for j,k in enumerate(ks)}
 H,E=initial_forms(M,Rmap,[1]*(n+1),10,13,7)
 alpha=[H.get((11,1,tuple(int(i==j) for i in range(n+1))),0) for j in range(n)]
 e2=[E.get((13,1,tuple(2 if i==n else int(i==j) for i in range(n+1))),0) for j in range(n)]
 H2=[]
 for (w,z,e),c in H.items():
  if w==12:
   assert z==1 and sum(e)==2 and not e[-1]
   i,j=[i for i,k in enumerate(e) for _ in range(k)]
   H2.append((i,j,c))
 A=[0]*20
 for k in range(18,1,-1):
  if k<7 or M>>(k-7)&1:A[k]=(-comb(20,k)//19-sum(comb(j,k)*A[j] for j in range(k+1,19)))%19
 g3=p(comb(20,10)//19+sum(comb(j,10)*A[j] for j in range(10,19)))
 def P1(x,S):return p(S*(x*x-9*B0*x)+g3*(x**3-7*B0*B0*x)+G*x**13)
 def anchors(S):
  H1=p((35-63*B0)*S+(5-49*B0*B0)*g3-G)
  V1=p(P1(B0,S)-P1(1,S))
  Da=p((12+2-9*B0)*G)
  Ea=-Da%19;Eb=p((12*B0**11+2*B0-9*B0-9*(B0-1))*G)
  Ha=p((35-11)*G);Hb=p(-63*G);det=p(Ha*Eb-Hb*Ea)
  assert det
  da=p((-H1*Eb+Hb*V1)*pow(det,-1,19))
  db=p((-Ha*V1+Ea*H1)*pow(det,-1,19))
  D=[];U1=[]
  for i,r in enumerate(R):
   v=sc(rr[i][i],S)
   v=U.fadd(v,r,-9*B0*S-7*B0*B0*g3)
   v=U.fadd(v,U.fmul(rr[i][i],r),g3);v=U.fadd(v,p13[i],G)
   v=U.fadd(v,O,-P1(1,S)-Da*da+9*G*db);v=U.fadd(v,r,-9*G*db)
   U1.append(v)
   de=U.fadd(sc(p11[i],12*G),r,2*G);de=U.fadd(de,O,-9*B0*G)
   if i==0 or i==c0:D.append(Z)
   else:D.append(sc(U.fmul(v,U.finv(de)),-1))
  FP=p(S*(4-9*B0)+g3*(12-7*B0*B0)+13*G*2**12-9*G*db)
  f2=p(G*(comb(12,2)*2**10+1));f3=p(G*comb(12,3)*2**9)
  assert f2
  V2=p((-FP+f3*U1[c0][0]*pow(f2,-1,19))*pow(f2,-1,19))
  assert not any(U1[c0][1:])
  return D,U1[c0][0],V2
 D0,s0,v0=anchors(0);D1,s1,v1=anchors(1)
 return alpha,e2,H2,D0,[U.fadd(y,x,-1) for x,y in zip(D0,D1)],s0,p(s1-s0),v0,p(v1-v0)
C=Counter()
for l in open('mult7-m2-balg-0-native.out'):
 M,q,G,n,*v=map(int,l.split());ks=tuple(v[:n]);T=v[n:];X=[j for j,a in enumerate(T) if a==c0]
 if not X:continue
 alpha,q2,H2,D0,D1,s0,s1,v0,v1=setup(M,ks,G)
 S=tuple(sum(a*R[x][j] for a,x in zip(q2,T))%19 for j in range(d))
 src=U.fadd(sc(S,s1),O,s0)
 A=[alpha[j] for j in X];K=sum(A)%19
 if not any(src):C['zero-source']+=1;print(0,l,end='');continue
 if K and not any(2*sum(a for j,a in enumerate(A) if m>>j&1)%19==K for m in range(1,(1<<len(A))-1)):C['first-excluded']+=1;continue
 V2=U.fadd(sc(S,v1),O,v0);W=sc(V2,10*K)
 S0=Z;S1=Z
 for x,g in zip(T,alpha):
  S0=U.fadd(S0,D0[x],g);S1=U.fadd(S1,D1[x],g)
 W=U.fadd(U.fadd(W,S0),U.fmul(S1,S))
 for i,j,h in H2:W=U.fadd(W,rr[T[i]][T[j]],h)
 if any(W):C['second-excluded']+=1;continue
 C['half-possible']+=1;print(1,l,end='')
print(dict(C),file=__import__('sys').stderr)

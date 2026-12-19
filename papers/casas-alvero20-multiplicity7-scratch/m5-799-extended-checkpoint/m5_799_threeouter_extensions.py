import sympy as S
from mult7_fast_field import HasseDDRing as Field
y,x=S.symbols('y x')
def tower(P,coef):
 p=sum(v*y**i for i,v in enumerate(P));g=sum(v*y**j*x**i for i,w in enumerate(coef) for j,v in enumerate(w))
 Norm=S.Poly(S.resultant(p,g,y),x,modulus=19)
 for f,m in S.factor_list(Norm)[1]:
  F=tuple(int(f.nth(i))%19 for i in range(f.degree()+1));n=len(F)-1;R=Field(1,1,F);z=(0,)*n;a=(1,)+z[1:];sc=lambda k:R.fadd(z,a,k)
  X=(0,1)+z[2:] if n>1 else sc(-F[0])
  U=[z]*len(P)
  def pp(V,k):
   W=a
   for j in range(k):W=R.fmul(W,V)
   return W
  for i,w in enumerate(coef):
   Xi=pp(X,i)
   for j,v in enumerate(w):U[j]=R.fadd(U[j],Xi,v)
  H=gcd(R,[sc(k) for k in P],U,z)
  if len(H)!=2:
   print('tower exception',F,len(H)-1); continue
  Y=R.fadd(z,R.fmul(H[0],R.finv(H[1])),-1)
  yield F,R,a,z,Y,X
def trim(A):
 A=A[:]
 while A and not any(A[-1]):A.pop()
 return A
def gcd(R,A,B,z):
 A=trim(A);B=trim(B)
 while B:
  D=A[:];w=R.finv(B[-1])
  while len(D)>=len(B):
   k=len(D)-len(B);u=R.fmul(D[-1],w)
   for i,v in enumerate(B):D[i+k]=R.fadd(D[i+k],R.fmul(u,v),-1)
   D=trim(D)
  A,B=B,D
 return A
def process(F,R,a,z,Y,X,mode):
 ad,mu=R.fadd,R.fmul
 sc=lambda k,x=a:ad(z,x,k)
 def pw(x,n):
  y=a
  for _ in range(n):y=mu(y,x)
  return y
 def delta(x,n):
  y=z
  for j in range(n):y=ad(y,pw(x,j))
  return y
 if mode=='special':
  b=z;c=a;d=Y;e=X
 else:
  c=Y;d=X;e=z
 q4=sc(-2,e);q3=ad(sc(8,pw(d,2)),mu(d,e),3)
 q2=ad(ad(ad(sc(-5,pw(c,3)),mu(e,pw(c,2)),-4),mu(c,pw(d,2)),-4),mu(mu(c,d),e),8)
 K0=ad(ad(ad(sc(192),q2,16),q3,5),q4,6)
 def A(t):return ad(sc(7,delta(t,12)),a)
 def B(t):return ad(ad(ad(ad(mu(K0,delta(t,12)),delta(t,5),16),mu(q4,delta(t,4))),mu(q3,delta(t,3))),mu(q2,delta(t,2)))
 if mode=='special':q1=z
 else:
  assert not any(A(c)) and not any(B(c))
  if not any(A(d)):
   print('double denominator',F,any(B(d)));return
  q1=sc(-1,mu(B(d),R.finv(A(d))))
 K=ad(K0,q1,7)
 if not any(K):return
 q0=ad(ad(ad(ad(ad(sc(-16),K,-1),q4,-1),q3,-1),q2,-1),q1,-1)
 Q=[q0,q1,q2,q3,q4,sc(16)]+[z]*6+[K];RD=[sc(i,x) for i,x in enumerate(Q)][1:]
 def ev(P,t):
  y=z
  for x in P[::-1]:y=ad(mu(y,t),x)
  return y
 assert not any(ev(Q,d)) and all(not any(ev(Q,x)) for x in (c,e) if any(x))
 if mode=='denom':
  T=gcd(R,[sc(-1,q1),sc(10,q2),ad(pw(d,2),mu(d,e),-2),sc(7,e),sc(3)],Q,z)
  if len(T)==1:return
  if len(T)>2:print('b extension after tower',F,len(T)-1);return
  b=sc(-1,mu(T[0],R.finv(T[1])));assert not any(ev(Q,b))
  if not any(b):return
 if (not any(e) and not any(q0)) or (any(e) and not any(ev(RD,e))):
  print('fundamental exception tower',F,b,c,d,e,K,q0);return
 u=ad(sc(2,e),d,-1)
 for U in [d]+([u] if u!=d and (not any(u) or not any(ev(Q,u))) else []):
  print('CASE',len(F)-1,int(not any(q0)),*F,*(v for x in (b,c,d,e,U,K,q0) for v in x),flush=True)
for line in open('m5-799-threeouter-special-debug.log'):
 if not line.startswith('ZEXT '):continue
 fixed,i,j,N,h,*v=map(int,line.split()[1:]);assert (fixed,i,j)==(1,2,3)
 P=v[:N+1];v=v[N+1:];C=[tuple(v[i:i+N]) for i in range(0,len(v),N)]
 for F,R,a,z,Y,X in tower(P,C):process(F,R,a,z,Y,X,'special')
for line in open('m5-799-threeouter-denom.log'):
 if not line.startswith('ZEXT '):continue
 mode,N,h,*v=map(int,line.split()[1:]);assert mode==2
 P=v[:N+1];v=v[N+1:];C=[tuple(v[i:i+N]) for i in range(0,len(v),N)]
 for F,R,a,z,Y,X in tower(P,C):process(F,R,a,z,Y,X,'denom')

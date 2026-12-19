from math import comb
import sympy as S
from pivot_lift import Ring
t,b=S.symbols('t b');s=447;ks=[k for k in range(8,19) if s>>(k-8)&1]
coef=[0]*20
for i in range(18,1,-1):
 if i<8 or i in ks:coef[i]=(-comb(20,i)//19-sum(comb(j,i)*coef[j] for j in range(i+1,19)))%19
g6=(comb(20,14)//19+sum(comb(j,14)*coef[j] for j in range(14,19)))%19
num=7*pow(4*g6%19,-1,19)%19
print('g6',g6,'lambda numerator',num,flush=True)
q=[0]*6+[1];W=[0,b,1,1,1,1]
for i in reversed(range(1,6)):q[i]=S.Poly(-sum(comb(8+j,8+i)*q[j]*W[i]**(j-i) for j in range(i+1,7)),b,modulus=19).as_expr()
P=lambda z:sum(h*z**i for i,h in enumerate(q));D=(b-1)**5
N=S.Poly(num*(b**11-1)+D*(P(b)-P(1)),b,modulus=19)
print('outer b polynomial',N.as_expr(),flush=True)
def trim(A,Z):
 while A and A[-1]==Z:A.pop()
 return A
def gcd(U,V,R,Z):
 def rem(A,B):
  A=A[:];inv=R.finv(B[-1])
  while len(A)>=len(B):
   j=len(A)-len(B);u=R.fmul(A[-1],inv)
   for i,v in enumerate(B):A[i+j]=R.fadd(A[i+j],R.fmul(v,u),-1)
   trim(A,Z)
  return A
 while V:U,V=V,rem(U,V)
 return [R.fmul(x,R.finv(U[-1])) for x in U]
for f,m in [(S.Poly(b,b,modulus=19),1),*N.factor_list()[1]]:
 if f in (S.Poly(b-1,b,modulus=19),):continue
 d=f.degree();R=Ring(1,1,tuple(int(f.nth(i)) for i in range(d+1)));Z=(0,)*d;O=R.one[:d]
 def conv(P):
  Q=S.Poly(P,b,modulus=19)%f
  return tuple(int(Q.nth(i))%19 for i in range(d))
 L=R.fadd(Z,R.finv(conv(D)),num);Q=[conv(v) for v in q]
 Q[0]=tuple(-x%19 for x in L)
 for x in Q[1:]:Q[0]=R.fadd(Q[0],x,-1)
 H=[R.fadd(Z,v,comb(8+j,8)%19) for j,v in enumerate(Q)]
 U=Q+[Z]*4+[L];G=gcd(U,H,R,Z)
 zer=not any(Q[0]) and not any(Q[1])
 while len(G)>1 and G[0]==Z:G=G[1:]
 print('nonzero f',f.as_expr(),'zero H8',zer,'nonzero H8',G,flush=True)
# f=0 and b=1: all low witnesses except b,H8 are the exact center.
q=[0,(-comb(14,9))%19]+[0]*4+[1]
q[0]=-sum(q)-num
Q=S.Poly(num*t**11+sum(v*t**i for i,v in enumerate(q)),t,modulus=19)
H=S.Poly(sum(comb(8+i,8)*v*t**i for i,v in enumerate(q)),t,modulus=19)
print('zero f',Q.nth(0),S.gcd(Q,H).as_expr(),flush=True)

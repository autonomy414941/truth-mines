from math import comb
import sympy as S
x=S.symbols('x')
p=lambda z:S.Poly(z,x,domain=S.ZZ)
for M,m,g in [(799,5,16),(2207,5,15),(575,6,18),(895,7,13)]:
 k=((comb(7+m,7)-1)*g)%19
 Q=k*x**12+g*x**m-k-g
 print(M,'K',k,'Q0',(-k-g)%19,'Q1prime', (12*k+m*g)%19)
 if M==2207:
  U=x*Q;print('linear pair gcd',S.gcd(S.Poly(U,x,modulus=19),S.Poly(U.subs(x,3*x),x,modulus=19)).as_expr())
 A=[p(0)]*21;A[20]=p(1)
 for j in range(18,1,-1):
  if j>=7 and not(M>>(j-7)&1):continue
  v=p(1+x if j==7 else 1)
  r=p(1)
  for i in range(j+1,21):r*=v;A[j]-=comb(i,j)*A[i]*r
 H=p(19)+sum((i-1)*A[i] for i in range(2,19))
 E=sum(sum(A[i]*comb(i,j) for i in range(j,21))*p(x**(j-7)) for j in range(7,21))
 print('gcd',S.gcd(H,E).as_expr(),flush=True)

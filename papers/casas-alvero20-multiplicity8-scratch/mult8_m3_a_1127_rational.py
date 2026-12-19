import sympy as S
from math import comb
from weighted_pivot import initial_forms
s=1127;ks=[k for k in range(8,19) if s>>(k-8)&1]
z=S.symbols('z');W=S.symbols('X:7')
coeff=[0]*20
for j in range(18,1,-1):
 if j<8 or j in ks:coeff[j]=(-comb(20,j)//19-sum(comb(k,j)*coeff[k] for k in range(j+1,19)))%19
g3=(comb(20,11)//19+sum(comb(k,11)*coeff[k] for k in range(11,19)))%19
H,T=initial_forms(s,dict(zip(ks,range(6))),[1]*7,8,12,8)
def form(D,wt,K):
 return sum(g*pow(K,-v,19)*S.prod(x**j for x,j in zip(W,e)) for (w,v,e),g in D.items() if w==wt)
def p(v):return S.Poly(v,z,modulus=19)
def solve(A,b):
 A=[list(map(int,r))+[bb] for r,bb in zip(A,b)];n=len(b)
 for i in range(n):
  j=next((j for j in range(i,n) if A[j][i]%19),None)
  if j is None:return None
  A[i],A[j]=A[j],A[i];u=pow(A[i][i],-1,19);A[i]=[u*x if j==n else u*x%19 for j,x in enumerate(A[i])]
  for j in range(n):
   if j==i:continue
   v=A[j][i]%19;A[j]=[x-v*y for x,y in zip(A[j],A[i])]
 return [p(x[-1]).as_expr() for x in A]
for b,c in [(13,0),(16,16),(14,14),(15,1),(1,1),(1,18)]:
 q2=-11*c;q1=-10*q2*b-55*b*b;q0=-9*q1-45*q2-165;l=-(1+q2+q1+q0);Q=p(z*(l*z**11+z**3+q2*z*z+q1*z+q0));K=(l*g3)%19
 G=S.gcd(Q,p(Q.as_expr().subs(z,(-10*c-16*z)*8)))
 for g,m in G.factor_list()[1]:
  if g.degree()>1:print('nonlinear',b,c,g.as_expr());continue
  x=-int(g.nth(0))%19;y=((-10*c-16*x)*8)%19
  if x==y==c:continue
  # Repeated inactive root does not enter the first-order H1 and is not a problem.
  roots=sorted({1,b,c,x,y}-{0});base=(1,b,c,z,x,y)
  C=form(T,11,K);N=form(T,12,K)
  A=[];bb=[]
  for u in roots:
   subs=dict(zip(W,(*base,u)));cc=[0]*len(roots)
   for i,a in enumerate((*base,u)):
    if a in roots:cc[roots.index(a)]+=int(S.diff(C,W[i]).subs(subs))
   A.append([k%19 for k in cc]);bb.append(-N.subs(subs))
  rt=solve(A,bb)
  if rt is None or any(not Q.diff().eval(u) for u in roots):print('singular',b,c,x,y);continue
  F=form(H,10,K).subs(dict(zip(W,(*base,0))))
  M=form(H,9,K)
  for i,a in enumerate(base):
   if a in roots:F+=S.diff(M,W[i])*rt[roots.index(a)]
  R=S.gcd(p(F),Q)
  print(b,c,x,y,R.as_expr(),flush=True)

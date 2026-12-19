import sympy as S
from math import comb
from weighted_pivot import initial_forms
s=727;ks=[k for k in range(8,19) if s>>(k-8)&1]
z=S.symbols('z');W=S.symbols('X:8')
coeff=[0]*20
for j in range(18,1,-1):
 if j<8 or j in ks:coeff[j]=(-comb(20,j)//19-sum(comb(k,j)*coeff[k] for k in range(j+1,19)))%19
g3=(comb(20,11)//19+sum(comb(k,11)*coeff[k] for k in range(11,19)))%19
H,T=initial_forms(s,dict(zip(ks,range(7))),[1]*8,8,12,8)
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
for A,B in zip(open('mult8-m3-a-all.in'),open('mult8-m3-a-all.out')):
 d,*V=map(int,A.split()); G=B.split()
 if d!=2 or V[1]!=0 or V[0]!=1 or V[4] or V[6]:continue
 b,c=V[3],V[5]
 q2=-11*c;q1=-10*q2*b-55*b*b;q0=-9*q1-45*q2-165;l=-(1+q2+q1+q0);Q=lambda t:t*(l*t**11+t**3+q2*t*t+q1*t+q0);K=(l*g3)%19
 P=p(sum(int(v.split(',')[0])*z**i for i,v in enumerate(G[7].strip(';').split(';'))))
 for u in range(19):
  if P.eval(u):continue
  R=S.gcd(p(Q(z)),p(Q(2*c+8*z+10*u)))
  for x in range(19):
   if R.eval(x):continue
   y=(2*c+8*x+10*u)%19
   if x==u==y==c:continue
   roots=sorted({1,b,c,x,u,y}-{0});base=(1,b,c,x,z,u,y)
   C=form(T,11,K);N=form(T,12,K);A1=[];bb=[]
   for v in roots:
    subs=dict(zip(W,(*base,v)));cc=[0]*len(roots)
    for i,a in enumerate((*base,v)):
     if a in roots:cc[roots.index(a)]+=int(S.diff(C,W[i]).subs(subs))
    A1.append([k%19 for k in cc]);bb.append(-N.subs(subs))
   rt=solve(A1,bb)
   if rt is None or (b,c)==(13,0):print('singular',b,c,x,u,y,flush=True);continue
   F=form(H,10,K).subs(dict(zip(W,(*base,0))))
   M=form(H,9,K)
   for i,a in enumerate(base):
    if a in roots:F+=S.diff(M,W[i])*rt[roots.index(a)]
   R2=S.gcd(p(F),p(Q(z)))
   print(b,c,x,u,y,R2.as_expr(),flush=True)

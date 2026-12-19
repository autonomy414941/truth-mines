import ast,sympy as S
from itertools import product
from math import comb
from collections import Counter
from mult7_fast_field import HasseDDRing as Field
C=Counter()
def go(w,vars,eqs,P,vals):
 n=len(P)-1;R=Field(1,1,P);zero=(0,)*n;one=(1,)+zero[1:]
 ad,mu=R.fadd,R.fmul;sc=lambda k:(k%19,)+zero[1:]
 def pw(x,k):
  z=one
  for _ in range(k):z=mu(z,x)
  return z
 def trim(B):
  while B and not any(B[-1]):B.pop()
  return B
 def remainder(A,B):
  A=A[:];f=R.finv(B[-1])
  while len(A)>=len(B):
   v=mu(A[-1],f);i=len(A)-len(B)
   for j,w in enumerate(B):A[i+j]=ad(A[i+j],mu(v,w),-1)
   trim(A)
  return A
 def gcd(A,B):
  A,B=trim(A[:]),trim(B[:])
  while B:A,B=B,remainder(A,B)
  return A
 def at(expr,var,vals):
  if expr==0:return []
  poly=S.Poly(expr,*vars,modulus=19) if vars else None
  g=[zero]*(poly.degree(var)+1)
  for ex,c in poly.terms():
   u=sc(int(c))
   for k,x in enumerate(vars):
    if x!=var and ex[k]:u=mu(u,pw(vals[x],ex[k]))
   i=ex[vars.index(var)];g[i]=ad(g[i],u)
  return trim(g)
 def recurse(vals):
  rem=[x for x in vars if x not in vals]
  if not rem:
   roots=[zero,one]+[vals[x] for x in vars]
   if len(set(roots))!=len(roots):return
   V=[roots[i] for i in w];q=[zero]*6+[one]
   for i in range(5,-1,-1):
    for j in range(i+1,7):q[i]=ad(q[i],mu(q[j],pw(V[i],j-i)),-comb(j+7,i+7))
   def ev(x):
    y=zero
    for p in q[::-1]:y=ad(mu(y,x),p)
    return y
   assert all(not any(ev(p)) for p in roots[1:])
   if not any(V[0]) and any(q[1]):C['a-zero-dd']+=1;return
   g=gcd(q,[mu(sc(i),c) for i,c in enumerate(q)][1:])
   ff=V[5];dif=zero
   for j in range(1,7):dif=ad(dif,mu(q[j],pw(ff,j-1)),j)
   status='simple' if (any(ff) and any(dif)) or (not any(ff) and any(q[0])) else 'singular-f'
   C[n,status]+=1
   print('PROFILE',status,n,*P,*(r for p in V for r in p),*(r for p in q for r in p),flush=True)
   return
  v=rem[-1];allowed=set(vals)|{v}
  A=[]
  for eq in eqs:
   if eq.free_symbols<=allowed:
    B=at(eq,v,vals)
    if B:A=gcd(A,B) if A else B
  if not A:print('POSITIVE DIM',w,vars,v,flush=True);return
  roots=[t for t in product(range(19),repeat=n) if not any(__import__('functools').reduce(lambda s,x:ad(mu(s,t),x),reversed(A),zero))]
  R0=A[:]
  for r in roots:
   while len(R0)>1 and not any(remainder(R0,[ad(zero,r,-1),one])):
    B=[zero]*(len(R0)-1);r0=R0[:]
    for i in range(len(B)-1,-1,-1):
     B[i]=r0[i+1];r0[i]=ad(r0[i],mu(r,B[i]))
    R0=B
   recurse(vals|{v:r})
  if len(R0)>1:print('EXT',w,P,vals,v,R0,flush=True);C['EXT']+=1
 recurse(vals)
for name in ['m6-575-inner-saturate.log','m6-575-inner-saturate-r4.log']:
 for l in open(name):
  if ' LIVE' not in l:continue
  p,q=l.split(' LIVE',1);w=ast.literal_eval(p);k=max(w)
  if k==1:go(w,[],[],(0,1),{});continue
  vs=list(S.symbols('a2:'+str(k+1)));E=[g for g in S.sympify(q.strip()) if S.Symbol('inv') not in g.free_symbols]
  A=[S.Poly(g,vs[-1],modulus=19) for g in E if g.free_symbols<={vs[-1]}]
  assert A;D=A[0]
  for g in A[1:]:D=S.gcd(D,g)
  for f,m in S.factor_list(D)[1]:
   n=f.degree();P=tuple(int(f.nth(i))%19 for i in range(n+1));v=((-P[0])%19,) if n==1 else (0,1)+(0,)*(n-2)
   go(w,vs,E,P,{vs[-1]:v})
print(C)

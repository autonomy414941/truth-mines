from mult7_fast_field import HasseDDRing as Field
import ast
import sympy as S
from math import comb
from collections import Counter
a2,a3=S.symbols('a2 a3');C=Counter()
for l in open('m5-weighted-inner-scenarios.log'):
 if ' live' not in l:continue
 h,tail=l.split(' live',1);w=ast.literal_eval(h);k=max(w)
 if k==1:Ps=[(0,1)]; E=[]
 else:
  _,tail=tail.split('] ',1);E=S.sympify(tail.strip())
  x=a2 if k==2 else a3
  assert not E[-1].has(a2 if k==3 else a3)
  Ps=[tuple(int(f.nth(j))%19 for j in range(f.degree()+1)) for f,_ in S.factor_list(S.Poly(E[-1],x,modulus=19))[1]]
 for P in Ps:
  n=len(P)-1;R=Field(1,1,P);z=(0,)*n;o=(1,)+z[1:];ad=R.fadd;mu=R.fmul;sc=lambda k:(k%19,)+z[1:]
  def pw(z,i):
   g=o
   for _ in range(i):g=mu(g,z)
   return g
  x0=(0,1)+z[2:] if n>1 else sc(-P[0])
  V=[z,o]
  if k==2:V.append(x0)
  if k==3:
   L=S.Poly(-E[0].subs(a2,0),a3,modulus=19);v=z
   for (j,),c in L.terms():v=ad(v,pw(x0,j),int(c))
   V.extend([v,x0])
  if len(set(V))!=len(V):continue
  W=[V[i] for i in w];q=[z]*5+[o]
  for i in range(4,-1,-1):
   for j in range(i+1,6):q[i]=ad(q[i],mu(q[j],pw(W[i],j-i)),-comb(7+j,7+i))
  def sm(x): 
   v=z
   for y in q[::-1]:v=ad(y,mu(v,x))
   return v
  assert all(not any(sm(x)) for x in V if any(x))
  def rem(A,B):
   A=A[:]
   while len(A)>=len(B):
    v=mu(A[-1],R.finv(B[-1]));d=len(A)-len(B)
    for j,b in enumerate(B):A[d+j]=ad(A[d+j],mu(v,b),-1)
    while A and not any(A[-1]):A.pop()
   return A
  A=q;B=[mu(sc(i),y) for i,y in enumerate(q)][1:]
  while B:A,B=B,rem(A,B)
  C[n,any(q[0]),len(A)-1]+=1
  print('PROFILE',n,*(int(x) for x in P),*(x for v in W for x in v),*(x for v in q for x in v),flush=True)
print(C,flush=True)

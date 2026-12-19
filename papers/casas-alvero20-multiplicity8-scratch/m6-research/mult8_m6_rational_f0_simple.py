import json
import sympy as S
from math import comb
from itertools import combinations
from collections import Counter
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace(' assert any(s)',' if not any(s):return ("integer-corner", tuple(free))'))
t=S.symbols('t');s=447;ks=[k for k in range(8,19) if s>>(k-8)&1]
coef=[0]*20
for i in range(18,1,-1):
 if i<8 or i in ks:coef[i]=(-comb(20,i)//19-sum(comb(k,i)*coef[k] for k in range(i+1,19)))%19
g6=(comb(20,14)//19+sum(comb(k,14)*coef[k] for k in range(14,19)))%19
count=Counter()
for obj in json.load(open('mult8-m6-rational.json')):
 A,typ,q,l,gs=[obj[k] for k in ('A','kind','q','lam','gs')]
 if typ!=0 or A[5]!=0:continue
 if q[0]==0:
  j=next(i for i,k in enumerate(q) if k)
  if j<=3 and not any(A[:j]):count['small-tail']+=1;continue
 E=S.Poly(l*t**11+sum(v*t**i for i,v in enumerate(q)),t,modulus=19)
 if typ==0:F=[(S.Poly(t-g,t,modulus=19),1) for g in gs]
 else:
  F=E.factor_list()[1]
  if all(f.as_expr()!=t for f,m in F):F=[(S.Poly(t,t,modulus=19),1),*F]
 for f,m in F:
  d=f.degree();Z=(0,)*d;O=(1,*Z[1:]);R=HasseDDRing(5,l*g6%19,tuple(int(f.nth(i)) for i in range(d+1)))
  x=(-int(f.nth(0))%19,*Z[1:]) if d==1 else (0,1,*Z[2:]); B=[(a,*Z[1:]) for a in A]+[x,(A[-1],*Z[1:])]
  def poly(P,a):
   w=Z
   for v in P.all_coeffs():w=R.fadd(R.fmul(w,a),O,int(v))
   return w
  mult={}
  for a in set(B):
   n=0;P=E
   while not P.is_zero and not any(poly(P,a)):
    n+=1;P=P.diff()
   assert n or a==Z
   mult[a]=n
  def layouts(i,V,last):
   if i==len(B):yield V;return
   a=B[i];k=last.get(a,0)
   if a==Z and i:yield from layouts(i+1,V+[None],last)
   for j in range(min(mult[a],k+1)):
    yield from layouts(i+1,V+[(a,j)],{**last,a:max(k,j+1)})
  for L in layouts(0,[],{}):
   U=list(dict.fromkeys(h for h in L if h is not None));uu=[a for a,j in U]
   if len(U)<=1:continue
   W={k:U.index(j) if j in U else None for k,j in zip(ks,L)}
   R.hasse_mark=W[8];R.pairs=[(i,j) for i,j in combinations(range(len(U)),2) if uu[i]==uu[j]]
   o=[6]+[11]*len(U)+[10]*(1+len(R.pairs))
   try:
    z=rk(R,s,W,[1]*len(U),uu,o,5,8)
    if z=='not-singular':z=R.reject(s,W,[1]*len(U),uu,o,5,8)
   except (AssertionError,StopIteration) as e:z='engine-unresolved'
   ok=isinstance(z,tuple) and (isinstance(z[0],int) and isinstance(z[1],tuple) or z==(1,2) or z[0]=='half-next' and z[1]==2)
   count[(typ,'exclude' if ok else 'open')]+=1
   if not ok:print('open',A,typ,str(f.as_expr()),L,z,flush=True)
 print('done',A,dict(count),flush=True)

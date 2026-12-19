from itertools import product
from math import comb
import sympy as S
from weighted_pivot import initial_forms
ks=[7,8,9,10,11,14,18]
a,b,c,d,e,u,r,x=zz=S.symbols('a b c d e u r x')
jmax=8;h,q=initial_forms(2207,dict(zip(ks,range(7))),[1]*8,8,24,7)
def pol(F,pp,degree):
 return S.Add(*(v*S.prod(X**k for X,k in zip(zz,ex)) for (_,p,ex),v in F.items() if p==pp and sum(ex)==degree))
E=pol(q,1,5);Es=pol(q,1,6);ET=pol(q,0,12)
H=pol(h,1,1);Hs=pol(h,1,2);HU=pol(h,2,0)
assert HU
def eq(L,V,basis):
 Z=[L.subs(dict(zip(zz[:7],V)),simultaneous=True)]
 Q=Z[0]
 out=[Q.subs(x,t) for t in basis]
 if len(basis)>=3 and basis[1].name=='B' and basis[2].name=='D':
  out.append(S.cancel((Q.subs(x,basis[1])-Q.subs(x,basis[2]))/(basis[1]-basis[2])))
 # H7 condition has already defined the constant coefficient; eliminate it at a.
 P=S.Poly(Q,x)
 out.append(sum((comb(7+j,7)-1)*P.nth(j)*V[0]**(j-1) for j in range(1,P.degree()+1)))
 return out
def calc(raw,labels):
 A,B,D,R=S.symbols('A B D R')
 vars=(A,B,D,R) if raw==10 else (A,B,D)
 V0=[A,B,0,B,B,0,R] if raw==10 else [A,B,0,B,B,B,B]
 residue={A:1,B:14,D:14,R:10}
 ords=[1,3,4] if raw==10 else [1,3,4,5,6]
 for i,j in enumerate(ords):V0[j]=[B,D][labels[i]]
 basis=[A,B]+([D] if 1 in labels else [])+([R] if raw==10 else [])
 HH=lambda L:L.subs(dict(zip(zz[:7],V0)),simultaneous=True)
 E0=eq(E,V0,basis)+[HH(H)]
 J=S.Matrix(E0).jacobian(basis[1:]).subs(residue)
 forces=[eq(Es,V0,basis)+[HH(Hs)],eq(ET,V0,basis)+[0],[0]*(len(E0)-1)+[HU]]
 rows=[[int(k)%19 for k in list(J.row(i))+[S.sympify(col[i]).subs(residue) for col in forces]] for i in range(len(E0))]
 assert all(int(S.sympify(Y).subs(residue))%19==0 for Y in E0)
 m=len(basis)-1;rank=0
 for j in range(m):
  p=next((i for i in range(rank,len(rows)) if rows[i][j]),None)
  if p is None:continue
  rows[p],rows[rank]=rows[rank],rows[p];v=pow(rows[rank][j],-1,19);rows[rank]=[x*v%19 for x in rows[rank]]
  for i in range(len(rows)):
   if i!=rank:
    v=rows[i][j];rows[i]=[(x-v*y)%19 for x,y in zip(rows[i],rows[rank])]
  rank+=1
 print(raw,''.join(map(str,labels)),'rank',rank,m,'obstructions',[row[m:] for row in rows[rank:]],flush=True)
for raw,k in [(10,3),(14,5)]:
 for labels in product(range(2),repeat=k):
  if labels[0]==0:calc(raw,labels)

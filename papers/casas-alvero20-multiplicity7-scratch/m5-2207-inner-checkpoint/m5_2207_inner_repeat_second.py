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
s,t=S.symbols('s t')
def red(M,N):
 m=len(M[0]);rows=[[int(x)%19 for x in a]+[int(b)%19] for a,b in zip(M,N)];rank=0;ps=[]
 for j in range(m):
  p=next((i for i in range(rank,len(rows)) if rows[i][j]),None)
  if p is None:continue
  rows[p],rows[rank]=rows[rank],rows[p];v=pow(rows[rank][j],-1,19);rows[rank]=[x*v%19 for x in rows[rank]]
  for i in range(len(rows)):
   if i!=rank:
    v=rows[i][j];rows[i]=[(x-v*y)%19 for x,y in zip(rows[i],rows[rank])]
  ps.append(j);rank+=1
 if any(w[-1] for w in rows[rank:]):return rank,None,rows
 x=[0]*m
 for i,j in enumerate(ps):x[j]=rows[i][-1]
 return rank,x,rows
for pat,K in [('00000',15),('01000',15),('00111',6),('01111',6)]:
 A,B,D=S.symbols('A B D');basis=[A,B]+([D] if '1' in pat else []);var=basis[1:]
 V=[A,*[[B,D][int(j)] for j in pat[:1]],0,*[[B,D][int(j)] for j in pat[1:]]]
 res={A:1,B:14,D:14}
 HH=lambda L:L.subs(dict(zip(zz[:7],V)),simultaneous=True)
 E0=eq(E,V,basis)+[HH(H)]
 E1=eq(Es+K*ET,V,basis)+[HH(Hs)]
 E2=eq(pol(q,1,7)+K*pol(q,0,13),V,basis)+[HH(pol(h,1,3))]
 EK=eq(ET,V,basis)+[0]
 J=S.Matrix(E0).jacobian(var).subs(res)
 at=lambda a:[int(S.sympify(x).subs(res))%19 for x in a]
 rank,z,_=red(J.tolist(),[-x for x in at(E1)])
 assert rank==len(var) and z is not None,(pat,K,rank,z)
 zv=S.Matrix(z)
 g=at(E2)
 for i in range(len(E0)):
  g[i]=(g[i]+(zv.T*S.hessian(E0[i],var).subs(res)*zv)[0]*10+(S.Matrix([E1[i]]).jacobian(var).subs(res)*zv)[0])%19
 cols=[row+[v] for row,v in zip(J.tolist(),at(EK))]
 rk,sol,rows=red(cols,[-x for x in g])
 print(pat,K,z,rk,sol,'obstructions',[r[-1] for r in rows[rk:]],flush=True)

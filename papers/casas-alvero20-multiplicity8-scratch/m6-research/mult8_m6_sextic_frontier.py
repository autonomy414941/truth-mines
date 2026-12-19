from math import comb
from itertools import combinations
import sympy as S
from weighted_pivot import initial_forms
exec(open('mult8_m4_399_cubic.py').read().split('for S in ')[0].replace('from pivot_lift_hasse_dd import HasseDDRing',''))
s=447;ks=[k for k in range(8,19) if s>>(k-8)&1]
slots=[0,1,2,1,0,3,1,3]
a,b,c,f,t=S.symbols('a b c f t');V=(a,b,c,f,t)
H,Q=initial_forms(s,dict(zip(ks,slots)),[1]*len(V),25,33,8)
def form(D,v,d):
 return S.Poly(sum(k*S.prod(x**i for x,i in zip(V,e)) for (w,a,e),k in D.items() if a==v and sum(e)==d),*V,modulus=19).as_expr()
E=form(Q,1,6);Eq=form(Q,1,7);Eeta=form(Q,0,11)
F=form(H,1,2);Fq=form(H,1,3)
# constant at p^2 is beyond this weight cutoff; exact direct homogeneous H1 descent:
H0,_=initial_forms(s,dict(zip(ks,slots)),[1]*len(V),1,3,8);Fu=next(k for (w,v,ex),k in H0.items() if v==2 and not any(ex))
A0={a:11,b:17,c:18,f:1}
rows=[];dirs=[]
for x in (a,b,c,f):
 G=E.subs(t,x);K=Eq.subs(t,x);L=Eeta.subs(t,x)
 assert int(G.subs(A0))%19==0
 rows.append([int(S.diff(G,y).subs(A0))%19 for y in (a,b,c)])
 dirs.append([int(L.subs(A0))%19,int(K.subs(A0))%19,0])
assert int(F.subs(A0))%19==0
rows.append([int(S.diff(F,y).subs(A0))%19 for y in (a,b,c)])
dirs.append([0,int(Fq.subs(A0))%19,Fu])
p,M=reduce([r+d for r,d in zip(rows,dirs)],3)
print('rank',len(p),'projected eta,x,u',M[len(p):],flush=True)
for K in [(0,),(0,1),(1,),(1,2),(2,)]:
 R=[[r[3+i] for i in K] for r in M[len(p):]]
 b,Q=reduce(R,len(K));print(K,len(b),flush=True)

from itertools import product
from pivot_lift_hasse_dd import HasseDDRing
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
import sympy as S
x=S.symbols('x');ks=[7,8,9,10,13,14,18]
for b,c,d,r,s,pivot in [(18,18,1,12,18,1),(18,18,1,1,1,1),(0,7,8,8,8,8),(0,1,5,5,5,5)]:
 v=-11*d;w=15*c*d+2*c*c;y=-9*w*b+d*b*b+6*b**3;k=7*y+16*w+5*v+6;z=-8*y-17*w-6*v-7
 fac=S.factor_list(k*x**12+x**4+v*x**3+w*x*x+y*x+z,modulus=19)[1]
 for p,j in [(x,1)]+fac:
  G=tuple(int(q)%19 for q in reversed(S.Poly(p,x,modulus=19).monic().all_coeffs()));l=len(G)-1
  u0=(-G[0]%19) if l==1 else None
  values=[1,b,c,d,u0,r,s];repeat=[i for i,val in enumerate(values) if val==pivot]
  for bits in product(range(2),repeat=len(repeat)-1):
   mark=dict(zip(repeat,(0,)+bits)); rs=[];W={}
   for i,t in enumerate(values):
    if t==0:W[ks[i]]=None;continue
    tag=(t,mark.get(i,0)); 
    if tag not in rs:rs.append(tag)
    W[ks[i]]=rs.index(tag)
   R=HasseDDRing(8,k*6%19,G,precision=7);sc=lambda q:(q,)+(0,)*(l-1)
   vv=[sc(q) if q is not None else (0,1)+(0,)*(l-2) for q,j in rs]
   R.hasse_mark=W[7];R.pairs=[(i,j) for i in range(len(rs)) for j in range(i+1,len(rs)) if vv[i]==vv[j]]
   def F(V):return R.evaluation(2255,W,V,[1]*len(rs),7)
   V=[R.monomial(q,0) for q in vv];off=[9]+[12]*len(vv)+[11]*(1+len(R.pairs))
   def fn(V,n):return [R.digit(x,o+n) for x,o in zip(F(V),off)]
   assert not any(map(any,fn(V,0)))
   state='open'
   for n in range(1,5):
    B=fn(V,n);L=[]
    for j in range(len(V)):
     T=V[:];T[j]=R.add(T[j],R.monomial(sc(1),n));L.append([R.fadd(x,y,-1) for x,y in zip(fn(T,n),B)])
    P,C,A=solve(R,list(map(list,zip(*L))),B)
    if C is None:
     state=f'reject {n}' if len(P)==len(V) else f'singular inconsistent {n}';break
    if len(P)<len(V):state=f'singular consistent {n}';break
    V=[R.add(q,R.monomial(h,n)) for q,h in zip(V,C)]
   print(b,c,d,r,s,u0,l,bits,len(P),len(V),state,flush=True)

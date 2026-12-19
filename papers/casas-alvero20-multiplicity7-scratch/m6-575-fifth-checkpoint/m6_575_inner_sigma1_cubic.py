from itertools import product,combinations
from collections import Counter
exec(open('m6_575_inner_scale_one_zero_quadratic.py').read().split('frames=[]')[0])
P=(0,1);O=(1,);Z=(0,);T=Field(1,1,P)
def quotient(R,offsets,F,S,h):
 return [R.digit(q,i+h) for q,i in zip(F(S),offsets)]
for d,r in product((1,7,11),repeat=2):
 roots=list(dict.fromkeys([(1,0),(1,1),(d,0),(r,0)]))
 W={j:roots.index(t) for j,t in zip([7,8,9,10,11,12,16],[(1,0),(1,1),(1,1),(d,0),(1,1),(1,1),(r,0)])}
 n=len(roots);off=[6]+[21]*n+[18]
 R=ExtRing(3,O,P,precision=15);R.pairs=[];R.hasse_mark=W[7]
 E=lambda S:R.evaluation(575,W,S,[3]*n,7)
 at=lambda S,h:quotient(R,off,E,S,h)
 s=(-pow(6*r,-1,19))%19
 V=[R.monomial(((u*s)%19 if w==0 else 0,),0) for u,w in roots]
 B=at(V,3)
 outer=[i for i,(_,w) in enumerate(roots) if w==0];inner=[i for i,(_,w) in enumerate(roots) if w];assert len(inner)==1
 J=[]
 for i in range(n):
  S=V[:];S[i]=R.add(S[i],R.monomial(O,3));J.append([R.fadd(x,y,-1) for x,y in zip(at(S,3),B)])
 Jt=list(map(list,zip(*J)));Jout=[[row[i] for i in outer] for row in Jt]
 PV,CV,_=solve(R,Jout,B);assert CV is None and len(PV)==len(outer)
 dest=J[inner[0]]
 P1,C1,_=solve(R,Jout,dest);assert len(P1)==len(outer) and C1 is not None
 u=[O]*n
 for i,w in zip(outer,C1):u[i]=w
 V1=[R.add(x,R.monomial(h,1)) for x,h in zip(V,u)]
 p2=at(V1,2);P2,C2,_=solve(R,Jout,p2);assert C2 is not None
 for i,w in zip(outer,C2):V1[i]=R.add(V1[i],R.monomial(w,2))
 assert at(V1,1)==[Z]*len(off) and at(V1,2)==[Z]*len(off)
 g=[R.fadd(x,y,-1) for x,y in zip(at(V1,3),B)]
 PB,CB,_=solve(R,[row+[t] for row,t in zip(Jout,g)],B)
 print(d,r,'cubic',len(PB)-len(PV),CB,flush=True)

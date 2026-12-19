from collections import Counter
from itertools import product,combinations
from math import comb
exec(open('m6_575_inner_scale_one_zero_quadratic.py').read().split('frames=[]')[0])
P=(1,0,1);O=(1,0);Z=(0,0);T=Field(1,1,P);ad,mu=T.fadd,T.fmul
def sc(k,x=O):return ad(Z,x,k)
def ps(*X):
 v=Z
 for z in X:v=ad(v,z)
 return v
def power(x,k):
 v=O
 for _ in range(k):v=mu(v,x)
 return v
F=[(i,j) for i,j in product(range(19),repeat=2)]
rows=set()
for b,c in [(Z,Z),(O,Z),(Z,O),(O,O)]+[(z,O) for z in F if ps(power(z,2),sc(-4,z),sc(-8))==Z]:
 u=sc(10,c);v=ps(sc(90,mu(b,c)),sc(-45,power(b,2)))
 w=O if b==c==Z else ps(power(c or b,3),sc(-1,mu(u,power(c or b,2))),mu(v,c or b))
 if c==Z and b!=Z:w=ps(power(b,3),sc(-1,mu(u,power(b,2))),mu(v,b))
 rr=[x for x in F if ps(power(x,3),sc(-1,mu(u,power(x,2))),mu(v,x),sc(-1,w))==Z]
 assert len(rr)==3 and Z not in rr and (b==Z or b in rr) and (c==Z or c in rr)
 for e,f in product([Z]+rr,repeat=2):rows.add((b,c,e,f))
count=Counter()
def scan(d,r,rho):
 b,c,e,f=rho;scale=sc(-1,T.finv(sc(6,r)))
 raw=[(O,0),(b,1),(c,1),(d,0),(e,1),(f,1),(r,0)];nodes=list(dict.fromkeys((x,w) for x,w in raw if x!=Z))
 A={j:(None if x==Z else nodes.index((x,w))) for j,(x,w) in zip([7,8,9,10,11,12,16],raw)}
 pairs=[(i,j) for i,j in combinations(range(len(nodes)),2) if nodes[i][1]==nodes[j][1]==1]
 R=ExtRing(2,O,P,precision=12);R.pairs=pairs;R.hasse_mark=A[7]
 S=[R.monomial(mu(scale,x) if not w else Z,0) for x,w in nodes]
 off=[4]+[14]*len(nodes)+[12]*(1+len(pairs))
 E=lambda V:R.evaluation(575,A,V,[2]*len(nodes),7)
 at=lambda V,h:[R.digit(t,k+h) for t,k in zip(E(V),off)]
 B=at(S,2)
 if any(any(R.digit(t,j)) for t,k in zip(E(S),off) for j in range(k+2)):
  count['leading fail']+=1;return
 J=[]
 for i in range(len(nodes)):
  Sv=S[:];Sv[i]=R.add(Sv[i],R.monomial(O,2));J.append([ad(x,y,-1) for x,y in zip(at(Sv,2),B)])
 Jt=list(map(list,zip(*J)))
 piv,solveB,_=solve(R,Jt,B)
 if not any(rho):
  count['all zero labels']+=1;return
 outer=[i for i,(_,w) in enumerate(nodes) if not w];inner=[i for i,(_,w) in enumerate(nodes) if w]
 vec=[x if w else Z for x,w in nodes]
 res=[ps(*(mu(J[j][i],vec[j]) for j in inner)) for i in range(len(off))]
 ps0,cc0,_=solve(R,[[row[j] for j in outer] for row in Jt],res)
 if cc0 is None:
  count['no fractional tangent']+=1
  if solveB is None:count['empty']+=1;return
  print('Integral-or-deeper',d,r,rho,nodes,flush=True);return
 if len(ps0)!=len(outer):count['outer singular']+=1;print('OuterSing',d,r,rho,flush=True);return
 for j,v in zip(outer,cc0):vec[j]=v
 E1=[R.add(x,R.monomial(v,1)) for x,v in zip(S,vec)]
 E2=[R.add(x,R.monomial(sc(-1,v),1)) for x,v in zip(S,vec)]
 quad=[sc(10,ad(ad(x,y),z,-2)) for x,y,z in zip(at(E1,2),at(E2,2),B)]
 qmat=[row+[v] for row,v in zip(Jt,quad)]
 pQ,cQ,_=solve(R,qmat,B)
 if len(pQ)==len(piv):
  count['quad zero']+=1
  print('QuadZero',d,r,rho,'offset solvable',solveB is not None,nodes,vec,flush=True);return
 if cQ is None:
  count['empty']+=1;return
 assert pQ[-1]==len(nodes)
 print('Half-or-deeper',d,r,rho,'lambda²',cQ[-1],nodes,vec,flush=True);count['half-or-deeper']+=1
for d,r in product((O,sc(7),sc(11)),repeat=2):
 for rho in sorted(rows):scan(d,r,rho)
 print('COUNT',d,r,count,flush=True)

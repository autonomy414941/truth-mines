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

for delta,A,B,C,D,E in [(1,9,-8,-3,-8,3),(7,-7,-7,-5,12,-5),(11,-5,0,0,0,-4)]:
 cnt=Counter()
 for b,c,e,f in sorted(rows):
  if c!=f:continue
  df=power(ad(e,f,-1),2)
  p2=ps(sc(B,power(b,2)),sc(C,mu(b,f)),sc(D,power(f,2)),sc(E,df))
  balance=ad(p2,sc(2*A,df))
  if e!=f and p2==Z:print("P2zero",delta,b,c,e,f,flush=True)
  if e!=f and balance==Z:print("balanced",delta,b,c,e,f,flush=True)
  if p2!=Z:cnt['P2 nonzero']+=1
  elif e==f:cnt['P2zero e=f']+=1
  else:cnt['P2zero e-not-f']+=1
 print(delta,cnt)

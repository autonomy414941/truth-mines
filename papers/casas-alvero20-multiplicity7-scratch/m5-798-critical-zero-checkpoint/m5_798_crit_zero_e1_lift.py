from itertools import product,combinations
from m5_native_ring import FastExt,Field
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
ks=[8,9,10,11,15,16]
for L in open('m5-798-crit-zero-e1.log'):
 if not L.startswith('CASE '):continue
 N,qzero,*v=map(int,L.split()[1:]);G=tuple(v[:N+1]);v=v[N+1:];b,c,d,u,K=[tuple(v[i:i+N]) for i in range(0,len(v),N)]
 assert qzero and not any(d) and not any(u)
 a=(1,)+(0,)*(N-1);z=(0,)*N;assert c==a
 raw=[b,c,d,a,u,a]
 nz=(2 if not any(b) else 1)
 ne=(2 if b==a else 1)
 IX=[i for i,x in enumerate(raw) if i not in (3,5) and (x==z or x==a and ne>1)]
 vv=[range(nz+1) if raw[i]==z else range(ne) for i in IX]
 for bits in product(*vv):
  T=dict(zip(IX,bits));V0=[];W={}
  for i,x in enumerate(raw):
   z0=(x,T.get(i,0))
   if z0==(z,0):W[ks[i]]=None;continue
   if z0 not in V0:V0.append(z0)
   W[ks[i]]=V0.index(z0)
  rs=[j for x,j in V0 if x==z]
  if not 1 in rs and 2 in rs:continue
  ring=FastExt(7,K,G,precision=4);ring.hasse_mark=None
  ring.pairs=[(i,j) for i,j in combinations(range(len(V0)),2) if V0[i][0]==V0[j][0]]
  off=[10 if W[10]==W[15] else 9,10]+[12]*(len(V0)-1)+[11]*len(ring.pairs)
  idx=V0.index((a,0))
  def F(V):
   H,*Q=ring.evaluation(798,W,V,[1]*len(V0),7);Y=Q[idx]
   return [H,ring.add(Y,H,-14)]+[ring.add(x,Y,-1) for j,x in enumerate(Q[:len(V0)]) if j!=idx]+Q[len(V0):]
  V=[ring.monomial(x,0) for x,j in V0]
  bad=[(i,j,ring.digit(x,j)) for i,(x,o) in enumerate(zip(F(V),off)) for j in range(o+1) if any(ring.digit(x,j))]
  if bad:print('leading',N,b,bits,bad,flush=True);continue
  for n in range(1,8):
   B=[ring.digit(x,o+n) for x,o in zip(F(V),off)];L=[]
   for j in range(len(V)):
    T=V[:];T[j]=ring.add(T[j],ring.monomial(a,n));L.append([ring.fadd(ring.digit(x,o+n),w,-1) for x,o,w in zip(F(T),off,B)])
   P,C,D=solve(ring,list(map(list,zip(*L))),B)
   if len(P)!=len(V):print(N,b,bits,'rank',n,len(P),len(V),C is None,flush=True);break
   if C is None:print(N,b,bits,'reject',n,flush=True);break
   V=[ring.add(x,ring.monomial(w,n)) for x,w in zip(V,C)]
  else:print(N,b,bits,'open',flush=True)

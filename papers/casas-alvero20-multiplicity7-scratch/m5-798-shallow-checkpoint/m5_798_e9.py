from itertools import product
import ast
s=open('m4_grouped_exact.py').read();exec(s[:s.index('for line')])
R=HasseDDRing(1,1,(1,0,1));a=(1,0);z=(0,0);ks=[8,9,10,11,15,16]
def pw(x,j):
 t=a
 for _ in range(j):t=R.fmul(t,x)
 return t
pal=[z]+[u for u in product(range(19),repeat=2) if pw(u,12)==a]
D=[]
for l in open('m5-798-layouts.log'):
 if not l.startswith('LAY '):continue
 *X,T=ast.literal_eval('('+l[4:].strip().replace(') (','), (')+')')
 if not any(T):continue
 if next(x for x in X if any(x))!=a:continue
 for b in pal:D.append(([b,*X,X[2]],R.fadd(z,T,-1)))
for vl,K in D:
 ring=ExtRing(9,K,(1,0,1),precision=4)
 ix=list(dict.fromkeys(q for q in vl if any(q)));W={k:(ix.index(q) if any(q) else None) for k,q in zip(ks,vl)}
 ring.hasse_mark=None;ring.pairs=[]
 def F(V):
  H,*E=ring.evaluation(798,W,V,[1]*len(ix),7)
  return [H]+[ring.add(y,H,-14) for y in E]
 V=[ring.monomial(q,0) for q in ix];off=[11]+[12]*len(ix); f=F(V)
 assert all(not any(ring.digit(q,j)) for q,o in zip(f,off) for j in range(o+1)),(vl,K)
 for n in range(1,8):
  B=[ring.digit(q,o+n) for q,o in zip(F(V),off)];L=[]
  for j in range(len(V)):
   T=V[:];T[j]=ring.add(T[j],ring.monomial(a,n));L.append([ring.fadd(ring.digit(q,o+n),w,-1) for q,o,w in zip(F(T),off,B)])
  P,C,A=solve(ring,list(map(list,zip(*L))),B)
  if len(P)!=len(ix):print('rank',vl,K,n,len(P),len(ix),C is None,flush=True);break
  if C is None:print('reject',vl,K,n,flush=True);break
  V=[ring.add(q,ring.monomial(w,n)) for q,w in zip(V,C)]
 else:print('open',vl,K,flush=True)
print('total',len(D),flush=True)

from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(8191)
count=0
for q,p in product(range(4,7),range(4,8)):
 P=[rng.sample(range(p),p) for i in range(q)]
 A=[[F(0)]*(2*p) for _ in range(q)]
 B=[[0]*p for _ in range(q)]
 D=q*p*2**(q-1)
 for s,z,t in product(range(q),range(p),range(2**(q-1))):
  v=P[s][z];B[s][z]+=1
  for k in range(1,q):
   i=(s+k)%q;b=t>>(k-1)&1
   o=(v+b)%p
   discard=2*v+b
   for j in range(2*p):A[i][j]+=int(j!=discard)
   B[i][o]+=1;v=P[i][o]
  u,w=2*z,2*v+1;l=(w-u)%(2*p)
  if any(m<1 or m%2!=1 for m in (l,2*p-l)):raise ValueError('not odd arcs')
  modes=[(u,l)] if l<p else [(w,2*p-l)] if l>p else [(u,l),(w,l)]
  for x,h in modes:
   short={(x+i)%(2*p) for i in range(h)}
   for j in range(2*p):A[s][j]+=(2*(1-F(1,h)) if j in short else 1)/F(len(modes))
 if any(m*p!=D for a in B for m in a):raise ValueError('seam law not uniform')
 if any(z>F(4,3)*(1-F(1,p))*D for a in A for z in a):raise ValueError('factor edge exceeded cap')
 count+=1
print('PASS exact arbitrary quotient permutations:',count)

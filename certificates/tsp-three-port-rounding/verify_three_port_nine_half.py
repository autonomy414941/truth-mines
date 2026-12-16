"""Exhaustive exact replay for unit-free half-integral nine-slot residual points."""
from collections import Counter
from itertools import combinations,permutations,product
P={0,1,2}; U={(3,4),(5,6),(7,8)}; n=9; ALL=(1<<n)-1
def e(a,b):return min(a,b),max(a,b)
AUT=[]
for p in permutations(P):
 for q in permutations(sorted(U)):
  for inv in product(range(2),repeat=3):
   AUT.append(p+tuple(v for pair,r in zip(q,inv) for v in pair[::1-2*r]))
seen=set(); accepted=Counter(); rejected=Counter(); failed=[]
def examine(H,kind):
 K=tuple(sorted(H))
 if K in seen or H&U:return
 seen.update(tuple(sorted(e(a[i],a[j]) for i,j in H)) for a in AUT)
 G=K+tuple(sorted(U))
 for s in range(1,1<<(n-1)):
  cap=sum((1 if i<len(H) else 2) for i,(a,b) in enumerate(G) if (s>>a^s>>b)&1)
  if cap<(2 if 0<s&7<7 else 4):rejected[kind]+=1;return
 accepted[kind]+=1
 S={1:[],2:[],4:[]};ng=len(G)
 for O in range(1<<ng):
  odd=0
  for j,(a,b) in enumerate(G):
   if O>>j&1:odd^=(1<<a)|(1<<b)
  tag=odd^7
  if tag not in S:continue
  rem=((1<<ng)-1)^O
  R=rem
  while True:
   reached=1
   while True:
    old=reached
    for j,(a,b) in enumerate(G):
     if (O|R)>>j&1 and ((reached>>a|reached>>b)&1):reached|=(1<<a)|(1<<b)
    if old==reached:break
   if reached==ALL:S[tag].append((O,R))
   if R==0:break
   R=(R-1)&rem
 # If some doubled half edge is chosen, no other state can use that edge.
 # Test three masks with bit operations instead of enumerating edge vectors.
 half=(1<<len(H))-1
 def conflict(a,b):
  return (a[1]&(b[0]|b[1])|b[1]&a[0])&half
 W=None
 for a,b in product(S[1],S[2]):
  if conflict(a,b):continue
  if (~(a[0]|b[0]))&(((1<<ng)-1)^half):continue
  for c in S[4]:
   if conflict(a,c) or conflict(b,c) or a[0]&b[0]&c[0]&half:continue
   if ((a[0]&b[0])|(a[0]&c[0])|(b[0]&c[0]))&~half!=((1<<ng)-1)^half:continue
   W=(a,b,c);break
  if W:break
 if W is None:failed.append((kind,G));print('FAIL',kind,G,flush=True);return
 Q=[tuple((o>>i&1)+2*(r>>i&1) for i in range(ng)) for o,r in W]
 # Direct replay, independent of the bitwise budget rejection above.
 for j,g in enumerate(G):
  load=sum(q[j] if g not in U else 2-q[j]%2 for q in Q)
  if load>(2 if g not in U else 4):raise ValueError('budget',G,Q)
 if any(sum(w for g,w in zip(G,q) if i in g)%2!=(i in P-{z})
        for z,q in enumerate(Q) for i in range(n)):raise ValueError('parity')
 print(kind,K,Q,flush=True)
for tail in permutations(range(1,n)):
 if tail[0]>tail[-1]:continue
 q=(0,)+tail
 examine({e(q[i-1],q[i]) for i in range(n)},9)
R=set(range(n))
for a in combinations(range(1,n),2):
 A={0,*a}; rem=R-A; m=min(rem)
 for b in combinations(sorted(rem-{m}),2):
  B={m,*b}; C=rem-B
  examine({e(u,v) for Z in (A,B,C) for u,v in combinations(Z,2)},3)
for k in (3,4):
 for A in combinations(range(n),k):
  B=sorted(R-set(A))
  for q in permutations(A[1:]):
   if q[0]>q[-1]:continue
   u=(A[0],)+q
   for t in permutations(B[1:]):
    if t[0]>t[-1]:continue
    v=(B[0],)+t
    examine({e(w[i-1],w[i]) for w in (u,v) for i in range(len(w))},(k,n-k))
print('orbits',accepted,'rejected',rejected,'failed',len(failed))
if failed: raise ValueError(failed)
if accepted!={9:32,3:2,(3,6):12,(4,5):11} or rejected!={9:7,3:1,(3,6):4,(4,5):4}:
 raise ValueError('orbit accounting')

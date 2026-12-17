from itertools import product
import sys
D=[0,1,3]
E=[(i,7+(i+d)%7) for i in range(7) for d in D]
S=[(0,3,7,11,12,15,20),(0,4,8,9,12,17,18),(0,5,6,9,13,17,18),(1,4,7,10,13,16,19),(1,4,7,11,12,15,19),(1,5,6,9,13,16,19),(2,3,6,10,14,15,18),(2,3,8,10,14,16,20),(2,5,8,11,14,17,20)]
def check(q,msg):
 if not q:raise ValueError(msg)
def transform(p,q):
 T=[E.index((p[i],7+q[j-7])) for i,j in E]
 check(len(set(T))==21,'edge automorphism')
 return T
X=transform([0,1,3,2,6,5,4],[0,1,4,3,2,6,5])
A=transform([(i+1)%7 for i in range(7)],[(i+1)%7 for i in range(7)])
B=transform([2*i%7 for i in range(7)],[(2*i+1)%7 for i in range(7)])
W={0}
for _ in range(21):
 W|={T[i] for i in W for T in (A,B)}
check(len(W)==21,'input orbit')
def cells(M,e):
 x,y=E[e]
 A,B=([j for j,f in enumerate(E) if j!=e and v in f] for v in (x,y))
 return [sum(i in T and j in T for T in M) for i,j in product(A,B)]
if '--negative' in sys.argv:S[0]=S[1]
for M,C in ((S,[0,3,3,0]),([tuple(X[i] for i in T) for T in S],[3,0,0,3])):
 for T in M:
  check(len(T)==7 and len({v for i in T for v in E[i]})==14,'perfect matching')
 check(all(sum(i in T for T in M)==3 for i in range(21)),'uniform marginals')
 check(cells(M,0)==C,'incoming extreme')
 count=0
 for j in range(1,len(E)):
  if not set(E[0])&set(E[j]):
   check(min(cells(M,j))>=1,'outgoing eligible')
   count+=1
 check(count==16,'expected all disjoint outputs')
for s in range(1,1<<13):
 n=s.bit_count()
 k=sum((s>>u&1)!=(s>>v&1) for u,v in E)
 check(k>=(5 if 3<=n<=11 else 3),'cyclic cut bound')
print('PASS Heawood transfer: nine-template law, transitive input orbit, sixteen simultaneous outputs')

from itertools import combinations
import sys
E=[(i,7+(i+d)%7) for i in range(7) for d in (0,1,3)]
base=[0,1,2]*7
alt=[0,1,2,2,1,0,0,1,2,0,2,1,1,0,2,1,2,0,0,1,2]
P=[1,2,14,19]
def check(x,msg):
 if not x:raise ValueError(msg)
def combine(E,a,G,b,cap,ports):
 H=[];C=[]; off=1+max(v for e in E for v in e)
 for X,w,k in ((E,a,0),(G,b,off)):
  for i,(u,v) in enumerate(X):
   if not set((u,v))&set(X[cap]):
    H.append((u+k,v+k));C.append(w[i])
 mark=[]
 for i in ports:
  x=next(t for t in E[i] if t not in E[cap])
  y=next(t for t in G[i] if t not in G[cap])
  check(a[i]==b[i],'seam colors')
  mark.append(len(H))
  H.append((x,y+off));C.append(a[i])
 return H,C,mark
def components(E,c,t):
 V={v for e in E for v in e};R={v:{v} for v in V}
 for (u,v),d in zip(E,c):
  if d!=t:
   w=R[u]|R[v]
   for x in w:R[x]=w
 return {v:min(S) for v,S in R.items()}
def proper(E,c):
 V={v for e in E for v in e}
 return all(sorted(d for e,d in zip(E,c) if v in e)==[0,1,2] for v in V)
B,c,mark=combine(E,base,E,base,0,P)
_,d,_=combine(E,base,E,alt,0,P)
if "--negative" in sys.argv:
 d = c[:]  # Erase the second extreme without invalidating properness.
g=mark[0]
def typebit(c):
 P=[[i for i,e in enumerate(B) if v in e and i!=g] for v in B[g]]
 return c[P[0][0]]==c[P[1][0]]
check(typebit(c)!=typebit(d),'two extreme coloring types')
for x in (c,d):
 check(proper(B,x),'bad coloring')
 for t in range(3):
  C=components(B,x,t)
  check(len(set(C.values())) in (1,2),'factor quotient order')
  if len(set(C.values()))==2:
   check(sum(C[u]!=C[v] and y==t for (u,v),y in zip(B,x))>=8,'factor quotient cut')
ports=[i for i,e in enumerate(B) if i!=g and set(e)&set(B[g])]
H,z,cut=combine(B,c,B,c,g,ports)
check(proper(H,z),'joined proper')
C=components(H,z,2)
check(len(set(C.values()))==1,'no spanning cycle')
s=min(C);order=[s]; prev=None
while True:
 w=next(next(v for v in e if v!=s) for e,t in zip(H,z) if t!=2 and s in e and prev not in e)
 if w==order[0]:break
 if w in order:raise ValueError('not cycle')
 prev,s=s,w;order.append(w)
check(len(order)==44,'wrong graph order')
idx={v:i for i,v in enumerate(order)}
L=[(1<<idx[u],1<<idx[v]) for u,v in H]
full=(1<<len(order))-1
seam=tuple(cut)
nc=nt=0
for p in range(2):
 for U in combinations(range(len(order)),2+2*p):
  S=((1<<U[1])-(1<<U[0]))
  if p:S|=(1<<U[3])-(1<<U[2])
  J=[i for i,(a,b) in enumerate(L) if bool(a&S)!=bool(b&S)]
  check(len(J)>=3,'cut less than three')
  size=S.bit_count()
  if 3<=size<=41 and len(J)<=4:
   check(tuple(J)==seam,'unexpected nontrivial small cut')
   nc+=1
  nt+=1
check(nc==1,'not unique cyclic cut')
print('PASS 44-vertex overlap example and fresh Q6 extremes',nt)

# Independently enumerate every proper coloring of the Heawood torso.
# Conditioning on the four old cap port colors leaves both orders for
# the nonselected colors at each future seam endpoint.
buckets = {}
def collect(colors):
    i=len(colors)
    if i==len(E):
        buckets.setdefault(tuple(colors[j] for j in P),[]).append(colors)
        return
    for c in range(3):
        if all(c!=d or not (set(E[j])&set(E[i])) for j,d in enumerate(colors)):
            collect(colors+[c])
collect([])
check(len(buckets)==12 and all(len(a)==4 for a in buckets.values()), 'Heawood coloring census')
for K in buckets.values():
    for i in P:
        v=next(v for v in E[i] if v not in E[0])
        j=next(j for j,e in enumerate(E) if v in e and j!=i)
        check(len({a[j] for a in K})==2,'cap type flexibility')

# The degree-unbounded template has two parity cycles in color zero.
# Its cross-matching must not map a nontrivial cyclic interval to one.
for p in (7,11,13,17,19,23,29):
    n=2*p
    for start in range(n):
        for length in range(2,n-1):
            image={(t+(3 if t%2==0 else -5))%n
                   for t in ((start+i)%n for i in range(length))}
            check(all(not all((j+i)%n in image for i in range(length)) for j in image),
                  'unexpected invariant interval')
    for even in (0,2):
        for odd in (0,2):
            W={0}
            v=0
            for _ in range(1,n):
                v=(v+5-(even if v%2==0 else odd))%n
                W.add(v)
            check(len(W)==n,'complementary factor not Hamiltonian')
print('PASS Heawood color flexibility and arbitrary-degree torso fixtures')

# A K3,3 cap matching splits its factor into two stubs with exactly
# two remaining matched connections. The third packing member is
# artificial; couple opposite labels to avoid simultaneous use.
K=[(u,v) for u in range(3) for v in range(3,6)]
M={(0,3),(1,4),(2,5)}
F=[e for e in K if e not in M and not set(e)&{0,3}]
check(set(F)=={(1,5),(2,4)},'K3,3 split paths')
check(all(sum(v in piece for v in e)==1 for e in M-{(0,3)} for piece in F),
      'K3,3 split connector count')
for a,b in enumerate((1,2,0)):
    check(a!=2 or b!=2,'double artificial use')
    check(a<2 or b<2,'no remaining connection')
print('PASS minimal low-girth virtual edge coupling')

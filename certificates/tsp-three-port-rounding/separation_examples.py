from itertools import combinations
from fractions import Fraction as F

def e(a,b):return min(a,b),max(a,b)
Q=list(combinations(range(4),2))
U=[(3,4),(5,6)]
quarter={(0,1):2,(1,3):2,(0,4):1,(0,5):1,(2,3):1,(3,6):1,(4,5):3,(2,6):3}
half={(0,4):2,(0,6):2,(1,2):2,(1,5):2,(2,3):2,(3,6):2,(4,5):2}
def lift(y, units=U):
 E={}
 for j in range(4):
  for (a,b),w in y.items():E[a+7*j,b+7*j]=w
  for a,b in units:E[a+7*j,b+7*j]=4
 p=[0]*4
 for a,b in Q:E[7*a+p[a],7*b+p[b]]=4;p[a]+=1;p[b]+=1
 return E

def tight_all(V,E,target):
 half=[e for e,w in E.items() if w==target//4]
 unit=[e for e,w in E.items() if w==target//2]
 if set(half)|set(unit)!=set(E):raise ValueError('wrong inputs')
 def combos():
  yield from combinations(unit,2)
  for u in unit:
   for a,b in combinations(half,2):yield (u,a,b)
  yield from combinations(half,4)
 J={v:[] for v in V};mask=(1<<len(V))-1
 for a,b in E:J[a].append((a,b));J[b].append((a,b))
 ans=set()
 for K in combos():
  K=set(K); todo=[0]; R=1
  for v in todo:
   for ab in J[v]:
    a,b=ab;u=a^b^v
    if ab not in K and not (R>>u&1):R|=1<<u;todo.append(u)
  if R!=mask and sum(w for (a,b),w in E.items() if (R>>a^R>>b)&1)==target:ans.add(mask^R)
 return ans
V=set(range(28))
for y in (half,quarter):
    x=y|{g:4 for g in U}
    if any(sum(m for g,m in y.items() if i in g)!=4 for i in range(7)):raise ValueError('degree')
    for R in range(1,127):
        cut=sum(w for (a,b),w in x.items() if (R>>a^R>>b)&1)
        if cut<(4 if 0<(R&7)<7 else 8):raise ValueError('local cut')
    G=lift(y)
    groups=[{7*j+a for a in [3,4,5,6]} for j in range(4)] if y==quarter else []
    c={(a,b):8+int((a,b) not in G)-int(G.get((a,b))==4)
       +sum((a in R)!=(b in R) for R in groups) for a,b in combinations(sorted(V),2)}
    if min(c.values())<7 or max(c.values())>11:
        raise ValueError('strict metric cost enclosure')
    if any(sum(w for g,w in G.items() if i in g)!=8 for i in V):raise ValueError('global degree')
    if any(sum(w for (a,b),w in G.items() if (a in R)!=(b in R))!=8 for R in groups):
        raise ValueError('exposing cut')
G=lift(half)
T=tight_all(V,G,8)
if len(T)!=55:raise ValueError('tight cut count')
def cross(a,b):return a&b and a&~b and b&~a
H={a for a in T if all(not cross(a,b) for b in T)}
want=[1,2,8,9,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
S=sum(1<<i for i in want)
if S not in H:raise ValueError('not critical')
subs=[a for a in H if a!=S and not a&~S]
C=[a for a in subs if not any(a!=b and not a&~b for b in subs)]
L=[((1<<28)-1)^S,*sorted(C)]
w={}
for (a,b),m in G.items():
    i=next(i for i,t in enumerate(L) if t>>a&1)
    j=next(j for j,t in enumerate(L) if t>>b&1)
    if i!=j:w[e(i,j)]=w.get(e(i,j),0)+m
if len(L)!=6 or len(w)!=12 or set(w.values())!={2}:
    raise ValueError('not the claimed degree cut')
print('PASS two strict-metric fixtures and a JKW degree cut')

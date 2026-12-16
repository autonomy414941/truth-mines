"""Exact checks for the insertion transfers and small noncrossing diagrams."""
from functools import lru_cache
from itertools import combinations

G=[(0,1),(1,2),(2,3),(3,4),(1,3)]
def lift(u,v,r):
    return (u,1-u%2,1-v%2,v,1) if r else (u,u,v,v,2)
for u,v in [(1,1),(2,0),(0,2),(1,0),(0,1)]:
    for r in [0,1]:
        if r and (u,v)==(1,1):continue
        q=lift(u,v,r)
        d=[sum(w for e,w in zip(G,q) if i in e) for i in range(5)]
        if [d[0],d[4]]!=[u,v] or d[1]%2 or d[3]%2 or d[2]!=u+v:
            raise ValueError('degrees')
        R={2}
        for _ in range(5):
            for e,w in zip(G,q):
                if w and R.intersection(e):R.update(e)
        if R!={1,2,3}|({0} if u else set())|({4} if v else set()):
            raise ValueError('fragment reachability')
for T in (((1,1,0),(1,0,1),(0,1,1)),
          ((2,0,1),(0,1,0),(0,1,1)),
          ((0,2,1),(1,0,0),(1,0,1))):
    if tuple(map(sum,zip(*(lift(*x) for x in T))))!=(2,2,2,2,4):
        raise ValueError('budget')

@lru_cache(maxsize=None)
def match(q):
    if not q:return ((),)
    return tuple(((q[0],q[j]),)+A+B for j in range(1,len(q),2)
                 for A in match(q[1:j]) for B in match(q[j+1:]))

counts={}
for n in range(3,14,2):
    feasible=0
    H=[(i,(i+1)%n) for i in range(n)]
    for ports in combinations(range(n),3):
        P=set(ports)
        s={i:sum(p<i for p in ports)%3 for i in range(n) if i not in P}
        for U in match(tuple(i for i in range(n) if i not in P)):
            good=True
            for mask in range(1,1<<len(U)):
                A={i for j,e in enumerate(U) if mask>>j&1 for i in e}
                if sum((i in A)!=(j in A) for i,j in H)<4:good=False;break
            if good!=all(s[i]!=s[j] for i,j in U):raise ValueError('classification')
            feasible+=good
    counts[n]=feasible
if counts!={3:1,5:5,7:14,9:30,11:55,13:91}:raise ValueError('placement counts')
print('PASS port insertion and noncrossing placement checks')

"""Replay edge-word pruning by developing each open link path then closing it."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from functools import lru_cache
import json,sys

T=([frozenset(t) for t in json.load(open(sys.argv[1]))['T']] if sys.argv[1].endswith('.json')
   else [frozenset(map(int,l.split())) for l in open(sys.argv[1]) if l.strip()])
assert len(T)==len(set(T)) and all(len(t)==4 for t in T)
ridges=defaultdict(list)
edges=defaultdict(list)
for i,t in enumerate(T):
    for f in combinations(sorted(t),3):ridges[f].append(i)
    for e in combinations(sorted(t),2):edges[e].append(i)
assert all(len(q)==2 for q in ridges.values())
edge_faces=defaultdict(list)
modes=[]
pair=[]
for f,ends in ridges.items():
    j=len(modes)
    for e in combinations(f,2):edge_faces[e].append(j)
    short=[frozenset(e) for e in combinations(f,2) if len(edges[e])<=5]
    modes.append([dict(zip(f,p)) for p in permutations(f) if
                  all({dict(zip(f,p))[v] for v in e}==e for e in short)])
    pair.append(ends)

@lru_cache(None)
def table(options):
    n=len(options)
    accepted=[]
    for choices in product(*(range(len(a)) for a in options)):
        copy=[list(range(4))]
        for i in range(n-1):
            m=options[i][choices[i]]
            row=[-1]*4
            for a,b in m:row[b]=copy[-1][a]
            row[row.index(-1)]=i+4
            copy.append(row)
        parent=list(range(n+3))
        def root(x):
            while parent[x]!=x:x=parent[x]
            return x
        for a,b in options[-1][choices[-1]]:
            parent[root(copy[-1][a])]=root(copy[0][b])
        out=[{root(x) for x in t} for t in copy]
        if any(len(t)!=4 for t in out):continue
        if any((len(out[i]&out[j])!=3 if i==j+1 or (i==n-1 and j==0)
                else len(out[i]&out[j])>=3) for i in range(n) for j in range(i)):
            continue
        accepted.append(choices)
    return tuple(accepted)

relations=[]
for e,tets in edges.items():
    F=edge_faces[e]
    if all(len(modes[j])==1 for j in F):continue
    reach=defaultdict(list)
    for j in F:
        a,b=pair[j]
        reach[a].append((j,b));reach[b].append((j,a))
    assert all(len(reach[t])==2 for t in tets)
    jprev=-1;cur=min(tets);start=cur;order=[];links=[]
    while True:
        j,nxt=next((j,x) for j,x in reach[cur] if j!=jprev)
        order.append(cur);links.append(j)
        cur,jprev=nxt,j
        if cur==start:break
    assert len(order)==len(tets)
    roles=[]
    for k,t in enumerate(order):
        old=(T[t]&T[order[k-1]])-set(e);new=(T[t]&T[order[(k+1)%len(order)]])-set(e)
        p,=old;q,=new
        roles.append((*e,p,q))
    options=[]
    for k,j in enumerate(links):
        a,b=order[k],order[(k+1)%len(order)]
        maps=modes[j] if pair[j]==[a,b] else [{w:v for v,w in m.items()} for m in modes[j]]
        options.append(tuple(tuple(sorted((roles[k].index(v),roles[(k+1)%len(order)].index(w))
                                         for v,w in m.items())) for m in maps))
    rows=table(tuple(options))
    assert rows and (0,)*len(order) in rows
    relations.append((tuple(links),rows,e))

D=[(1<<len(q))-1 for q in modes]
rounds=[]
while True:
    changed=0
    for columns,rows,_ in relations:
        z=[0]*len(columns)
        for row in rows:
            if all(D[v]&(1<<a) for v,a in zip(columns,row)):
                for j,a in enumerate(row):z[j]|=1<<a
        for v,a in zip(columns,z):
            assert a&1
            if a!=D[v]:D[v]=a;changed+=1
    rounds.append((changed,sum(x!=1 for x in D)))
    if not changed:break
result=all(x==1 for x in D)
print(json.dumps({"facets":len(T),"relations":len(relations),"orbit_free_cache":table.cache_info().currsize,
                  "rounds":rounds,"proves_unique":result}))
if not result and '--tables-only' not in sys.argv:sys.exit(2)

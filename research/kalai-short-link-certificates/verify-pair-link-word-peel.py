"""Independent overlapping-link checker on a chart with a finite symmetry action."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import json, runpy, sys

A=json.load(open(sys.argv[1]))["A"]
sys.argv.append("--tables-only")
dat=runpy.run_path(str(Path(__file__).with_name("verify-edge-link-word-peel.py")))
T,pair,modes=dat["T"],dat["pair"],dat["modes"]
L={e:(seq,rows) for seq,rows,e in dat["relations"]}
face=[tuple(sorted(m[0])) for m in modes]
faceid={f:i for i,f in enumerate(face)}
tetid={t:i for i,t in enumerate(T)}
def image(f,g):return tuple(sorted(A[g][v] for v in f))
def image_tet(i,g):return tetid[frozenset(image(T[i],g))]
for a in A:
    assert len(set(a))==len(A)
    assert all(frozenset(a[v] for v in t) in tetid for t in T)

reps={e:min(image(e,g) for g in range(len(A))) for e in L}
allowed={e:set(range(len(L[e][1]))) for e in set(reps.values())}
trans={}
for e,rep in reps.items():
    g=next(g for g in range(len(A)) if image(rep,g)==e)
    src,rows=L[rep]; dst,out=L[e]
    out_index={r:i for i,r in enumerate(out)}
    fwd=[]; put=[]
    for j in src:
        u=faceid[image(face[j],g)];put.append(dst.index(u))
        swap=image_tet(pair[j][0],g)!=pair[u][0]
        def translated(p):
            return dict((A[g][y],A[g][x]) if swap else (A[g][x],A[g][y]) for x,y in p.items())
        fwd.append([modes[u].index(translated(p)) for p in modes[j]])
    see=[]
    for r in rows:
        x=[None]*len(dst)
        for i,v in enumerate(r):x[put[i]]=fwd[i][v]
        see.append(out_index[tuple(x)])
    assert len(set(see))==len(out)
    trans[e]={v:i for i,v in enumerate(see)}

constraints=[];used=set()
for e in sorted(allowed):
    for f in L:
        if e==f or not set(e)&set(f):continue
        orbit=min(tuple(sorted((image(e,g),image(f,g)))) for g in range(len(A)))
        if orbit in used:continue
        used.add(orbit)
        u,U=L[e];v,V=L[f]
        ids=sorted({x for j in u+v for x in pair[j]})
        nums={i:{w:4*k+t for t,w in enumerate(sorted(T[i]))} for k,i in enumerate(ids)}
        n=4*len(ids)
        common=[(u.index(j),v.index(j)) for j in set(u)&set(v)]
        face_set=set(u)|set(v)
        fixed=[j for j,(a,b) in enumerate(pair)
               if j not in face_set and a in nums and b in nums and len(modes[j])==1]
        maps={}
        for j in face_set|set(fixed):
            a,b=pair[j]
            maps[j]=[[(nums[a][x],nums[b][y]) for x,y in m.items()] for m in modes[j]]
        pairs=[(i,j,len(T[a]&T[b])==3) for i,a in enumerate(ids) for j,b in enumerate(ids[:i])]
        def compatibility(n,pairs,maps,fixed,u,v,U,V,common):
            cache={}
            def check(i,j):
                k=(i,j)
                if k in cache:return cache[k]
                X,Y=U[i],V[j]
                if any(X[a]!=Y[b] for a,b in common):return False
                P=list(range(n))
                def find(x):
                    while P[x]!=x:x=P[x]
                    return x
                for f,w in list(zip(u,X))+list(zip(v,Y))+[(h,0) for h in fixed]:
                    for a,b in maps[f][w]:P[find(a)]=find(b)
                R=[{find(x) for x in range(i,i+4)} for i in range(0,n,4)]
                valid=all(len(t)==4 for t in R) and all(
                    len(R[i]&R[j])<=(3 if linked else 2) for i,j,linked in pairs)
                cache[k]=valid
                return valid
            return check
        constraints.append((e,f,compatibility(n,pairs,maps,fixed,u,v,U,V,common)))

rounds=[]
while True:
    pre=sum(map(len,allowed.values()))
    for e,f,check in constraints:
        left,right=allowed[e],allowed[reps[f]]
        ok1,ok2=set(),set()
        for i in left:
            for p,j in trans[f].items():
                if j in right and not (i in ok1 and j in ok2) and check(i,p):
                    ok1.add(i);ok2.add(j)
        assert 0 in ok1 and 0 in ok2
        allowed[e]&=ok1
        allowed[reps[f]]&=ok2
    post=sum(map(len,allowed.values()))
    rounds.append([pre,post])
    if post==pre:break
covered={i for u,_ in L.values() for i in u}
assert all(len(m)==1 or i in covered for i,m in enumerate(modes))
proved=all(s=={0} for s in allowed.values())
print(json.dumps({"facets":len(T),"pair_constraints":len(constraints),"rounds":rounds,"proves_unique":proved}))
if not proved:sys.exit(2)

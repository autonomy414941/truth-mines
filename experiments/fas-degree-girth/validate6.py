import os
import random, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from minfas import girth
def g6decode(s):
    n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        v=ord(ch)-63; bits+= [(v>>k)&1 for k in range(5,-1,-1)]
    E=[]; t=0
    for j in range(1,n):
        for i in range(j):
            if bits[t]: E.append((i,j))
            t+=1
    return n,E
def strong(n,arcs):
    for rev in (0,1):
        adj=[[] for _ in range(n)]
        for u,v in arcs:
            if rev: adj[v].append(u)
            else: adj[u].append(v)
        seen={0}; st=[0]
        while st:
            x=st.pop()
            for y in adj[x]:
                if y not in seen: seen.add(y); st.append(y)
        if len(seen)<n: return False
    return True
def acyclic(n,arcs):
    indeg=[0]*n; adj=[[] for _ in range(n)]
    for u,v in arcs: adj[u].append(v); indeg[v]+=1
    q=[x for x in range(n) if indeg[x]==0]; c=0
    while q:
        x=q.pop(); c+=1
        for y in adj[x]:
            indeg[y]-=1
            if indeg[y]==0: q.append(y)
    return c==n
rng=random.Random(7); inst=[]
for n in (12,13,14,15,16,17):
    gs=subprocess.run(['geng','-C','-d2','-D3','-q',str(n),'0/50'],capture_output=True,text=True).stdout.split()
    tries=0; got=0
    while got<300 and tries<200000:
        tries+=1
        nn,E=g6decode(rng.choice(gs))
        arcs=[(u,v) if rng.random()<.5 else (v,u) for u,v in E]
        if not strong(nn,arcs) or girth(nn,arcs)<6: continue
        inst.append((nn,arcs)); got+=1
print(len(inst),"instances")
inp="\n".join(f"6 {n} {len(a)} "+" ".join(f"{u} {v}" for u,v in a) for n,a in inst)+"\n"
out=subprocess.run(['./bin/cycgen'],input=inp,capture_output=True,text=True).stdout.strip().split("\n")
ok=bad=0
for (n,a),o in zip(inst,out):
    t=o.split()
    if t[0]!='SAT': print("non-SAT", o[:40]); bad+=1; continue
    col=list(map(int,t[t.index('col')+1:]))
    good=all(acyclic(n,[a[i] for i in range(len(a)) if col[i]!=c]) for c in range(6)) and len(col)==len(a) and all(0<=c<6 for c in col)
    ok+=good; bad+= (not good)
print("verified",ok,"failed",bad)

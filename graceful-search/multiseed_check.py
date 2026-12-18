import os
HERE=os.path.dirname(os.path.abspath(__file__))
import json, subprocess, glob, sys
from multiprocessing import Pool
def best_of(p):
    recs=[json.loads(l) for l in open(p) if l.strip()]
    capped=[r for r in recs if r['kind']=='capped']
    if not capped: return None
    return max(capped, key=lambda r:r['nodes'])
def work(t):
    src,n,edges,cap,seed=t
    e=sorted(tuple(x) for x in edges)
    inp=f"{n}\n"+"\n".join(f"{u} {v}" for u,v in e)+"\n"
    out=subprocess.run([os.path.join(HERE,'backtrack2'),'90','300000000',str(seed),str(cap)],input=inp,capture_output=True,text=True,timeout=180)
    p=out.stdout.strip().split()
    return (src,seed,int(p[1]),p[2],int(p[4])) if len(p)>=5 else (src,seed,-1,'err',-1)
tasks=[]
caps={'c36':20000,'c40':20000,'c44':15000,'c48':10000,'h40':20000,'h52':8000,'h64':3000}
for p in sorted(glob.glob(os.path.join(HERE,'results2','*.jsonl'))):
    name=p.split('/')[-1].replace('.jsonl','')
    b=best_of(p)
    if not b: continue
    cap=caps[name.split('_')[0]]
    for s in (11,42,99): tasks.append((name,b['n'],b['edges'],cap,s))
    print(name,'orig nodes',b['nodes'],'count',b['count'],b['kind'])
res={}
with Pool(3) as pool:
    for src,seed,c,kind,nodes in pool.imap_unordered(work,tasks):
        res.setdefault(src,[]).append((seed,c,kind,nodes))
        print(src,'seed',seed,c,kind,'nodes',nodes,flush=True)
print('SUMMARY')
for src in sorted(res):
    v=sorted(res[src]); print(src,[(s,k,n) for s,c,k,n in v])

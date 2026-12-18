import os
HERE=os.path.dirname(os.path.abspath(__file__))
#!/usr/bin/env python3
"""Recount best trees from hillclimb JSONL files with big budgets.
Usage: recount_best.py OUT.jsonl BUDGET CAP FILE1.jsonl [FILE2...]
Per input file takes up to 6 best distinct trees (exact beats capped,
then lower count, then more nodes). Recounts with backtrack2 seed 0."""
import json, subprocess, sys, time
from multiprocessing import Pool
OUT=sys.argv[1]; BUDGET=sys.argv[2]; CAP=sys.argv[3]; FILES=sys.argv[4:]
def key(r):
    rank={'exact':0,'capped':1,'partial-unfound':2,'partial-found':3,'partial':4}.get(r.get('kind'),5)
    return (rank, r.get('count',10**18), -(r.get('nodes') or 0))
def work(t):
    src,n,edges=t
    e=sorted(tuple(x) for x in edges)
    inp=f"{n}\n"+"\n".join(f"{u} {v}" for u,v in e)+"\n"
    t0=time.time()
    out=subprocess.run([os.path.join(HERE,'backtrack2'),BUDGET,'2000000000','0',CAP],input=inp,capture_output=True,text=True,timeout=float(BUDGET)+60)
    p=out.stdout.strip().split()
    c,kind,nodes=(int(p[1]),p[2],int(p[4])) if len(p)>=5 else (-1,'err',-1)
    return {'src':src,'n':n,'edges':e,'count':c,'kind':kind,'nodes':nodes,'secs':round(time.time()-t0,1)}
tasks=[]; seen=set()
for f in FILES:
    recs=[]
    for line in open(f):
        line=line.strip()
        if line:
            r=json.loads(line)
            if 'edges' in r: recs.append(r)
    recs.sort(key=key)
    for r in recs[:6]:
        k=(r['n'],tuple(sorted(tuple(x) for x in r['edges'])))
        if k in seen: continue
        seen.add(k); tasks.append((f.split('/')[-1],r['n'],r['edges']))
print(f"recounting {len(tasks)} trees budget={BUDGET}s cap={CAP}",flush=True)
with open(OUT,'w') as fh, Pool(14) as pool:
    for rec in pool.imap_unordered(work,tasks):
        fh.write(json.dumps(rec)+'\n'); fh.flush()
        print(rec['src'],f"n={rec['n']}",rec['count'],rec['kind'],'nodes',rec['nodes'],flush=True)
print("RECOUNT-DONE")

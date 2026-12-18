import os
HERE=os.path.dirname(os.path.abspath(__file__))
#!/usr/bin/env python3
"""Exact recount of best trees: probe 3 seeds at small cap to pick the
cheapest order, then count exactly (order-invariant) with big budget.
Usage: recount2.py OUT.jsonl BUDGET FILE1.jsonl [FILE2...]"""
import json, subprocess, sys, time
from multiprocessing import Pool
OUT=sys.argv[1]; BUDGET=float(sys.argv[2]); FILES=sys.argv[3:]
def cnt(n,edges,seed,cap,budget,nlim='2000000000'):
    inp=f"{n}\n"+"\n".join(f"{u} {v}" for u,v in sorted(edges))+"\n"
    out=subprocess.run([os.path.join(HERE,'backtrack2'),str(budget),nlim,str(seed),str(cap)],input=inp,capture_output=True,text=True,timeout=budget+60)
    p=out.stdout.strip().split()
    return (int(p[1]),p[2],int(p[4])) if len(p)>=5 else (-1,'err',-1)
def work(t):
    src,n,edges=t; edges=[tuple(x) for x in edges]; t0=time.time()
    probes=[]
    for s in (11,42,99):
        c,k,nd=cnt(n,edges,s,1000,20)
        probes.append((nd if k=='capped' else 10**15,s,c,k,nd))
        if k=='exact':
            return {'src':src,'n':n,'edges':edges,'count':c,'kind':'exact','nodes':nd,'seed':s,'secs':round(time.time()-t0,1)}
    probes.sort(); seed=probes[0][1]
    c,k,nd=cnt(n,edges,seed,50_000_000,BUDGET)
    return {'src':src,'n':n,'edges':edges,'count':c,'kind':k,'nodes':nd,'seed':seed,'secs':round(time.time()-t0,1)}
tasks=[]; seen=set()
for f in FILES:
    recs=[json.loads(l) for l in open(f) if l.strip()]
    recs=[r for r in recs if 'edges' in r]
    if not recs: continue
    # best = last improvement record (hillclimb logs monotone bests)
    r=recs[-1]
    k=(r['n'],tuple(sorted(tuple(x) for x in r['edges'])))
    if k in seen: continue
    seen.add(k); tasks.append((f.split('/')[-1],r['n'],r['edges']))
print(f"exact-recounting {len(tasks)} best trees, budget {BUDGET}s each",flush=True)
with open(OUT,'w') as fh, Pool(14) as pool:
    for rec in pool.imap_unordered(work,tasks):
        fh.write(json.dumps(rec)+'\n'); fh.flush()
        print(rec['src'],f"n={rec['n']}",rec['count'],rec['kind'],'nodes',rec['nodes'],'seed',rec['seed'],flush=True)
print("RECOUNT2-DONE")

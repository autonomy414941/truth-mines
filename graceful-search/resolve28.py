import json
import os
HERE=os.path.dirname(os.path.abspath(__file__)), subprocess, sys, time
from multiprocessing import Pool
def work(r):
    n=r['n']; edges=r['edges']
    inp=f"{n}\n"+"\n".join(f"{u} {v}" for u,v in edges)+"\n"
    out=subprocess.run([os.path.join(HERE,'backtrack'),'10','0','999'],input=inp,capture_output=True,text=True,timeout=40)
    st=out.stdout.split('\n')[0] if out.stdout else 'ERR'
    nodes=None; f=None
    lines=out.stdout.strip().split('\n')
    if st=='SAT':
        f=[int(x) for x in lines[1].split()]
        # independent check
        m=len(edges)
        ok = sorted(f)==list(range(n)) and sorted(abs(f[u]-f[v]) for u,v in edges)==list(range(1,m+1))
        if not ok: st='BADLABEL'
        nodes=int(lines[2].split()[1]) if len(lines)>2 else None
    return {'id':r['id'],'n':n,'status':st,'nodes':nodes}
tasks=[]
for line in open(sys.argv[1] if len(sys.argv)>1 else 'results/calib28.jsonl'):
    r=json.loads(line)
    if r['status']!='SAT': tasks.append(r)
print(f"resolving {len(tasks)}", flush=True)
t0=time.time(); from collections import Counter; c=Counter()
mx=0
with open(sys.argv[2] if len(sys.argv)>2 else 'results/calib28_resolved.jsonl','w') as fh, Pool(14) as pool:
    for i,rec in enumerate(pool.imap_unordered(work,tasks,chunksize=16)):
        fh.write(json.dumps(rec)+'\n'); c[rec['status']]+=1
        if rec['nodes'] and rec['nodes']>mx: mx=rec['nodes']
        if (i+1)%2000==0: print(f"{i+1} {dict(c)} maxnodes={mx} t={time.time()-t0:.0f}s",flush=True)
print("DONE",dict(c),"maxnodes",mx,"secs",round(time.time()-t0,1))

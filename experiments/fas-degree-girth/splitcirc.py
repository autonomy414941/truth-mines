import os
import sys, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from minfas import girth
def split_base(N, outn):
    # base vertex x -> y=2x (in-port), z=2x+1 (out-port)
    arcs=[(2*x,2*x+1) for x in range(N)]
    for x in range(N):
        for y in outn(x): arcs.append((2*x+1,2*y))
    return 2*N, arcs
L=[]; meta=[]
for N in range(5,17):
    for a in range(1,N):
        for b in range(a+1,N):
            if (a+b)%N==0 or (2*a)%N==0 or (2*b)%N==0: continue
            if not any(((i*a+(3-i)*b)%N==0) for i in range(4)): continue
            n,arcs=split_base(N, lambda x:[(x+a)%N,(x+b)%N])
            g=girth(n,arcs)
            if g<6: continue
            meta.append((N,a,b,g)); L.append(f"6 {n} {len(arcs)} "+" ".join(f"{u} {v}" for u,v in arcs))
print(len(L), "instances", flush=True)
p=subprocess.run(['timeout','500','./bin/cycgen','20000000'],input="\n".join(L)+"\n",capture_output=True,text=True)
out=p.stdout.split("\n")
for mm,o in zip(meta,out): print(mm, o[:50])

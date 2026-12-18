import os
import sys, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from minfas import girth
def honeycomb(R, C, shift=0):
    # brick wall torus; vertex (i,j) -> i*C+j ; optional twist: row R wraps to row 0 shifted by 'shift' columns (shift even)
    idx=lambda i,j: (i%R)*C + (j%C)
    arcs=set()
    def addface(i,j,sign):
        cyc=[(i,j),(i,j+1),(i,j+2),(i+1,j+2),(i+1,j+1),(i+1,j)]
        def norm(p):
            a,b=p
            if a==R: return (0,(b+shift)%C)
            return (a%R,b%C)
        cyc=[norm(p) for p in cyc]
        if sign<0: cyc=cyc[::-1]
        for k in range(6):
            u=idx(*cyc[k]); v=idx(*cyc[(k+1)%6]); arcs.add((u,v))
    for i in range(R):
        for j in range(C):
            if (i+j)%2==0:
                col=j%3
                if col==0: addface(i,j,+1)
                elif col==1: addface(i,j,-1)
    return R*C, sorted(arcs)
RS=(2,4,6); CS=(6,12)
if __name__=="__main__":
    L=[]; meta=[]
    for R in RS:
        for C in CS:
            for sh in (0,2,4):
                if sh>=C: continue
                n,a=honeycomb(R,C,sh)
                # sanity: no digons, degree <=3
                s=set(a)
                if any((v,u) in s for u,v in a): meta.append((R,C,sh,'digon')); continue
                from collections import Counter
                d=Counter(); [d.update([u,v]) for u,v in a]
                g=girth(n,a)
                if g<6: continue
                meta.append((R,C,sh,n,len(a),max(d.values()),g)); L.append(f"6 {n} {len(a)} "+" ".join(f"{u} {v}" for u,v in a))
    out=subprocess.run(['./bin/cycgen','50000000'],input="\n".join(L)+"\n",capture_output=True,text=True).stdout.split("\n")
    k=0
    for mm in meta:
        if mm[3]=='digon': print(mm); continue
        print(mm, out[k][:60]); k+=1

"""Replay all two-seam width-four residual Euler laws and restricted separators."""
from itertools import combinations, permutations, product
import json
from pathlib import Path
import subprocess
import sys

PERMS = list(permutations(range(4)))

def canonical(q,a,b):
    return min(",".join(map(str,[q]+[z[4*i+j] for z in pair for i in p for j in r]))
               for p,r in product(PERMS,repeat=2) for pair in [(a,b),(b,a)])

def connected(e, word):
    g=[set() for _ in range(8)]
    deg=[0]*8
    outgoing=[0]*8
    for (u,v,_),m in zip(e,word):
        if m:
            g[u].add(v)
            g[v].add(u)
            deg[u]+=m
            deg[v]+=m
            outgoing[u]+=m
    seen={0}
    for _ in range(8):
        seen=seen.union(*(g[v] for v in seen))
    if len(seen)!=8 or any(v%2 for v in deg):
        raise ValueError("not connected Eulerian")
    return outgoing

def separator(e,c,q):
    # The eight prices are integer multiples of 1/8.
    pos={(u,v):i for i,(u,v,_) in enumerate(e)}
    least=None
    for p,r in product(PERMS,repeat=2):
        try:
            cover={pos[i,4+j] for i,j in enumerate(p)} | {pos[4+i,j] for i,j in enumerate(r)}
        except KeyError:
            continue
        parent=list(range(8))
        def root(f,i):
            while f[i]!=i:i=f[i]
            return i
        def join(f,u,v):
            i,j=root(f,u),root(f,v)
            if i==j:return False
            f[i]=j
            return True
        for j in cover:
            join(parent,*e[j][:2])
        remain=[j for j,(u,v,_) in enumerate(e) if root(parent,u)!=root(parent,v)]
        need=len({root(parent,i) for i in range(8)})-1
        for tree in combinations(remain,need):
            f=parent.copy()
            if all(join(f,*e[j][:2]) for j in tree):
                val=sum(c[j] for j in cover)+2*sum(c[j] for j in tree)
                least=val if least is None else min(least,val)
    if least is None or 3*q*least<=4*sum(c[j]*w for j,(_,_,w) in enumerate(e)):
        raise ValueError("not a separating price")

def main(executable,negative=False):
    data=json.loads(Path(__file__).with_name("width4_two_package.json").read_text())
    canonical_keys=set()
    separated=0
    for key,item in data.items():
        q,*z=map(int,key.split(','))
        a,b=z[:16],z[16:]
        canonical_keys.add(canonical(q,a,b))
        e=[(u,4+v,a[4*u+v]) for u,v in product(range(4),repeat=2) if a[4*u+v]]
        e.extend((4+v,u,b[4*u+v]) for u,v in product(range(4),repeat=2) if b[4*u+v])
        den,law=item[:2]
        if negative:
            law[0][1]="0"*len(law[0][1])
            negative=False
        if sum(w for w,_ in law)!=den:
            raise ValueError("wrong total mass")
        edge=[0]*len(e)
        rail=[0]*8
        for w,s in law:
            if w<=0 or len(s)!=len(e) or any(c not in "012" for c in s):
                raise ValueError("bad state")
            m=list(map(int,s))
            out=connected(e,m)
            for i,aij in enumerate(m):
                edge[i]+=w*aij
            for i,n in enumerate(out):
                rail[i]+=w*(2-n%2)
        if any(3*q*u>4*den*v for u,(_,_,v) in zip(edge,e)) or any(3*u>4*den for u in rail):
            raise ValueError("edge budget exceeded")
        if len(item)==3:
            separator(e,item[2],q)
            separated+=1
    got=set(subprocess.check_output([executable],text=True).split())
    if len(data)!=109 or canonical_keys!=got or separated!=3:
        raise ValueError("coverage mismatch")
    print("PASS 109 width-four Euler orbits and three restricted-family separators")

if __name__=="__main__":
    main(sys.argv[1],"--negative" in sys.argv[2:])

"""Exact Euler law and restricted-family separator replay."""
from itertools import permutations, product
from pathlib import Path
import json
import subprocess
import sys

PERMS = list(permutations(range(4)))

def edges(n, mats):
    return [(4*k+i,4*((k+1)%n)+j,mats[16*k+4*i+j])
            for k,i,j in product(range(n),range(4),range(4))
            if mats[16*k+4*i+j]]

def cover_price(n, es, price):
    pos={(u,v):j for j,(u,v,_) in enumerate(es)}
    choices=[]
    for layer in range(n):
        a,b=4*layer,4*((layer+1)%n)
        choices.append([tuple(pos[a+i,b+j] for i,j in enumerate(p)) for p in PERMS
                        if all((a+i,b+j) in pos for i,j in enumerate(p))])
    order=sorted(range(len(es)),key=lambda i:price[i])
    best=None
    for matching_tuple in product(*choices):
        match=[i for x in matching_tuple for i in x]
        f=list(range(4*n))
        def root(u):
            while f[u]!=u:u=f[u]
            return u
        def join(u,v):
            a,b=root(u),root(v)
            if a==b:return False
            f[a]=b
            return True
        for i in match:join(*es[i][:2])
        cost=sum(price[i] for i in match)
        for i in order:
            if join(*es[i][:2]): cost+=2*price[i]
        if len({root(i) for i in range(4*n)})!=1:
            raise ValueError("disconnected support")
        best=cost if best is None else min(best,cost)
    return best

def replay(n, q, a, item):
    g,law=item[:2]
    if sum(w for w,_ in law)!=g:
        raise ValueError("wrong state mass")
    es=edges(n,a)
    totals=[0]*len(es)
    rails=[0]*(4*n)
    for w,s in law:
        if w<=0 or len(s)!=len(es) or any(x not in "012" for x in s):
            raise ValueError("bad state")
        graph=[set() for _ in rails]
        degree=[0]*len(rails)
        outgoing=[0]*len(rails)
        for j,((u,v,_),m) in enumerate(zip(es,map(int,s))):
            if m:
                graph[u].add(v);graph[v].add(u)
            degree[u]+=m;degree[v]+=m;outgoing[u]+=m;totals[j]+=w*m
        seen={0}
        while True:
            nxt=seen.union(*(graph[i] for i in seen))
            if nxt==seen:break
            seen=nxt
        if len(seen)!=len(rails) or any(x%2 for x in degree):
            raise ValueError("not connected Eulerian")
        for i,x in enumerate(outgoing):
            rails[i]+=w*(2-x%2)
    if any(3*x>4*g for x in rails) or any(3*q*x>4*g*z for x,(_,_,z) in zip(totals,es)):
        raise ValueError("edge budget")
    if len(item)==3:
        c=item[2]
        v=cover_price(n,es,c)
        if v is None or 3*q*v<=4*sum(x*w for x,(_,_,w) in zip(c,es)):
            raise ValueError("not a restricted-family separator")

def main():
    executable=sys.argv[1]
    selected=int(sys.argv[2]) if len(sys.argv)>2 else 0
    for n,N,S in [(3,274,3),(4,178,2),(5,40,0)]:
        if selected and n!=selected:
            continue
        data=json.loads(Path(__file__).with_name(f"width4_multi_{n}_package.json").read_text())
        if len(data)!=N or sum(len(item)==3 for item in data.values())!=S:
            raise ValueError("wrong case count")
        for i,(key,item) in enumerate(data.items()):
            q,*a=map(int,key.split(','))
            if i==0 and "--negative" in sys.argv:
                item[1][0][1]="0"*len(item[1][0][1])
            replay(n,q,a,item)
        closure=set(subprocess.check_output([executable,str(n)],text=True).split())
        if n==5:
            values="\n".join(k.replace(","," ") for k in data)
            keys=set(subprocess.check_output([executable,str(n),"--canonical"],input=values,text=True).split())
        else:
            keys=set(data)
        if keys!=closure:
            raise ValueError("incomplete orbit coverage")
        print(f"PASS {n} seams: {N} Euler orbits and {S} restricted-family separators")

if __name__=="__main__":
    main()

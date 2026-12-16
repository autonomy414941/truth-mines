"""Complete simple support generation for eleven slots and thirteen edges."""
from pathlib import Path
from collections import Counter
from functools import lru_cache
import json

from functools import lru_cache
from collections import Counter
from itertools import permutations

@lru_cache(None)
def parts(t,k=0,lo=0):
    if k==0:
        if t==0:return ((),)
        return ()
    return tuple((i,)+v for i in range(lo,t+1) for v in parts(t-i,k-1,i))

def degree_sequences(b,t):
    return [tuple(2+x for x in seq) for seq in parts(2*t,b,1)]

def kernels(d):
    b=len(d);A=[[0]*b for _ in range(b)]
    autos=[p for p in permutations(range(b)) if tuple(d[i] for i in p)==d]
    def step(i,r):
        if i==b:
            a=tuple(A[x][y] for x in range(b) for y in range(x,b))
            if a==min(tuple(A[p[x]][p[y]] for x in range(b) for y in range(x,b)) for p in autos):
                yield a
            return
        def extend(j,t,s):
            if j==b:
                if t==0:yield from step(i+1,s)
                return
            for v in range(min(t,s[j])+1):
                A[i][j]=A[j][i]=v;s[j]-=v
                yield from extend(j+1,t-v,s)
                s[j]+=v
        for l in range(r[i]//2+1):
            A[i][i]=l
            yield from extend(i+1,r[i]-2*l,r.copy())
    yield from step(0,list(d))

@lru_cache(None)
def pure(n,lo=3):
    if not n:return 1
    return sum(pure(n-k,k) for k in range(lo,n+1))

def presentations(n,b,A):
    need=0;counts=[]
    it=iter(A)
    for i in range(b):
        for j in range(i,b):
            c=next(it)
            if c==0:continue
            if i==j:need+=2*c
            else:need+=c-1
            counts.append((c,i==j))
    if need>n-b:return 0
    ways=Counter({0:1})
    for c,loop in counts:
        out=Counter()
        for i,v in ways.items():
            for j in range(n-b-need-i+1):
                out[i+j]+=v*(len(parts(j,c)) if loop else len(parts(j,c-1))+(len(parts(j-1,c)) if j else 0))
        ways=out
    return sum(p*pure(n-b-need-a) for a,p in ways.items())

N=13
def groups(n,A):
    for a in range(n):
        for b in range(a,n):
            w=next(A)
            if w:yield a,b,w

def cycle_parts(k,small=3):
    if not k:
        yield ()
        return
    for t in range(small,k+1):
        for R in cycle_parts(k-t,t):yield (t,)+R

def admissible_threads(k,A,budget):
    G=list(groups(k,iter(A)))
    lower=[]
    for a,b,c in G:lower.append(2*c if a==b else c-1)
    suffix=[sum(lower[j:]) for j in range(len(G)+1)]
    def rec(j,budget,code):
        if j==len(G):
            for R in cycle_parts(budget):yield code,R
            return
        a,b,c=G[j]
        for t in range(lower[j],budget-suffix[j+1]+1):
            if a==b:
                V=[tuple(2+x for x in Q) for Q in parts(t-2*c,c)]
                V=[Q for Q in V if all(x%2==0 for x in Q)]
            else:
                V=[(0,)+tuple(1+x for x in Q) for Q in parts(t-(c-1),c-1)]
                if t>=c:V.extend(tuple(1+x for x in Q) for Q in parts(t-c,c))
            for L in V:
                recode=code+tuple((a,b,s) for s in L)
                yield from rec(j+1,budget-t,recode)
    if suffix[0]<=budget:yield from rec(0,budget,())

def build(k,code,R):
    G=[];u=k
    for a,b,s in code:
        L=[a,*range(u,u+s),b];u+=s
        G.extend((min(x,y),max(x,y)) for x,y in zip(L,L[1:]))
    for n in R:
        L=list(range(u,u+n));u+=n
        G.extend((min(x,y),max(x,y)) for x,y in zip(L,L[1:]+L[:1]))
    if u!=N or len(set(G))!=len(G):raise ValueError('not simple')
    return tuple(sorted(G))

def degree_positive(G):
    adj=[0]*N
    for a,b in G:adj[a]|=1<<b;adj[b]|=1<<a
    mate=[-1]*N
    def add(a,seen):
        cand=adj[a]
        while cand:
            bit=cand&-cand;cand-=bit;b=bit.bit_length()-1
            if seen[b]:continue
            seen[b]=True
            if mate[b]<0 or add(mate[b],seen):
                mate[b]=a;return True
        return False
    if any(not add(a,[False]*N) for a in range(N)):return False
    reach=[0]*N
    for a in range(N):
        R=adj[a]
        while R:
            bit=R&-R;R-=bit;reach[a]|=1<<mate[bit.bit_length()-1]
    for i in range(N):
        for j in range(N):
            if reach[j]>>i&1:reach[j]|=reach[i]
    return all((reach[mate[b]]>>a&1) and (reach[mate[a]]>>b&1) for a,b in G)

def dim(G):
    A=[set() for _ in range(N)]
    for i,j in G:A[i].add(j);A[j].add(i)
    R=set(range(N));bips=0
    while R:
        u=R.pop();C={u:0};Q=[u];bip=True
        for a in Q:
            for x in A[a]:
                if x not in C:C[x]=1-C[a];R.remove(x);Q.append(x)
                elif C[x]==C[a]:bip=False
        bips+=bip
    return len(G)-N+bips

if __name__=='__main__':
    for t in (1,):
        H=set();dimhist=Counter();raw=0
        for b in range(1,2*t+1):
            for d in degree_sequences(b,t):
                for A in kernels(d):
                    for code,R in admissible_threads(b,A,N-b):
                        G=build(b,code,R);raw+=1
                        if dim(G)>3 or not degree_positive(G):continue
                        H.add(G)
        for G in H:dimhist[dim(G)]+=1
        print('excess',t,'raw presentations',raw,'distinct surviving presentations',len(H),'dimension',dimhist)
        Path(f'thirteen-support-excess-{t}.json').write_text(json.dumps(sorted(H),separators=(',',':')))

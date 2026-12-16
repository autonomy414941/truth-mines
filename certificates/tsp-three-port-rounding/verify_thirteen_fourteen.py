"""Exact standard replay of the thirteen-slot fourteen-residual-edge certificate."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from lzma import decompress
from math import gcd
from pathlib import Path
from struct import unpack_from
from sys import argv

p=Path(__file__).parent
R=decompress((p/'thirteen-fourteen-orbits.xz').read_bytes())
W=decompress((p/'thirteen-fourteen-laws.xz').read_bytes())
if '--test-missing' in argv:W=W[:-1]
N=87404; L=33961
if len(R)!=31*N:raise ValueError('catalogue size')

pairs=tuple((i,i+1) for i in range(3,13,2))
pair_of=tuple(-1 if i<3 else (i-3)//2 for i in range(13))
keys=tuple(combinations(range(5),2))
index={ab:i for i,ab in enumerate(keys)}
cuts=[]
for m in range(1,32):
    P={i for i in range(5) if m>>i&1}
    if len(P)>1:cuts.append((tuple(index[a,b] for a,b in combinations(sorted(P),2)),len(P)-1))

def universal(ab,d,Y):
    a,b=ab;u,v=pairs[a];w,x=pairs[b]
    q0,q1,q2,q3=(Y.get((i,j),0) for i in (u,v) for j in (w,x))
    D,O=q0+q3,q1+q2
    if D+O!=d:return False
    return ((4*D>=d and 4*O>=d)
            or (4*O<d and 4*min(q0,q3)<=d)
            or (4*D<d and 4*min(q1,q2)<=d))

j=0
def var():
    global j
    x=0;q=1
    while j<len(W):
        a=W[j];j+=1
        x+=(a&127)*q
        if a<128:return x
        q*=128
        if q>1<<64:raise ValueError('varint too wide')
    raise ValueError('missing law')

strict=0;fixed=0
H=Counter();K=Counter();seen=set()
for i in range(0,len(R),31):
    d,stab,z=R[i:i+3]
    if d not in (4,6,8,10) or not stab or 23040%stab or z not in range(1,6):
        raise ValueError('orbit metadata',i//31)
    q=R[i+3:i+31]
    G=tuple((q[j]>>4,q[j]&15) for j in range(0,28,2))
    Q=tuple(q[j] for j in range(1,28,2))
    if G!=tuple(sorted(set(G))) or any(not 0<=a<b<13 or (a,b) in pairs for a,b in G):
        raise ValueError('residual support',i//31)
    if any(not 0<w<d for w in Q) or gcd(d,*Q)!=1:
        raise ValueError('weights',i//31)
    key=(d,q)
    if key in seen:raise ValueError('duplicate orbit',i//31)
    seen.add(key)
    degree=[0]*13;E=[0]*10
    for (a,b),w in zip(G,Q,strict=True):
        degree[a]+=w;degree[b]+=w
        if a>=3:E[index[pair_of[a],pair_of[b]]]+=w
    if degree!=[d]*13 or any(sum(E[j] for j in S)>b*d for S,b in cuts):
        raise ValueError('local region',i//31)
    Y=dict(zip(G,Q,strict=True))
    good=any(universal(ab,d,Y) for ab in keys)
    if good!=(z<5):raise ValueError('contraction certificate',i//31)
    H[d]+=1;K[z]+=1;fixed+=23040//stab
    if good:continue
    strict+=1
    k,t=var(),var()
    if not k or not t:raise ValueError('empty law')
    M=[0]*3;B=[0]*19
    for _ in range(t):
        if j+4>len(W):raise ValueError('missing law state')
        v=unpack_from('<I',W,j)[0];j+=4
        if v>>28:raise ValueError('noncanonical bit packing')
        w=var()
        if w<=0:raise ValueError('law weight')
        q=[(v>>(2*j))&3 for j in range(14)]
        if max(q)>2:raise ValueError('multiplicity')
        O=0
        R0=[0]*8
        for (a,b),m in zip(G,q,strict=True):
            if m&1:O^=(1<<a)|(1<<b)
            if not m:continue
            a=a if a<3 else 3+pair_of[a]
            b=b if b<3 else 3+pair_of[b]
            R0[a]|=1<<b;R0[b]|=1<<a
        reach=1
        for _ in range(7):
            U=reach
            while U:
                bit=U&-U;U-=bit;reach|=R0[bit.bit_length()-1]
        if reach!=255:raise ValueError('disconnected row',i//31)
        r=7^(O&7)
        if r not in (1,2,4):raise ValueError('port parity',i//31)
        M[r.bit_length()-1]+=w
        for a,b in pairs:
            u=(O>>a)&1
            if u!=((O>>b)&1):raise ValueError('unit parity',i//31)
            q.append(2-u)
        for j0,c in enumerate(q):B[j0]+=w*c
    if M!=[k]*3 or any(a*d>4*k*b for a,b in zip(B,Q+(d,)*5,strict=True)):
        raise ValueError('law budget',i//31)
if strict!=L or j!=len(W) or fixed!=2003425920:
    raise ValueError('coverage or unread data',strict,j,len(W),fixed)
if H!={4:67229,6:17943,8:1960,10:272} or K!={1:2673,2:9841,3:15257,4:25672,5:33961}:
    raise ValueError('enumeration distribution',H,K)
print('PASS all 87404 thirteen-slot fourteen-edge orbits, 33961 exact irreducible laws')

if '--regenerate' in argv:
    from pathlib import Path
    from subprocess import Popen,run
    from sys import executable
    from tempfile import TemporaryDirectory
    from canonical_thirteen import canon
    import json
    with TemporaryDirectory() as tmp:
        for f in ('expand_thirteen_kernels.py','canonical_thirteen_supports.py'):
            run([executable,'-E','-B','-O',str(p/f)],cwd=tmp,check=True)
        P=[Popen([executable,'-E','-B','-O',str(p/'thirteen_excess_one_checkpoint.py'),str(i),'2'],cwd=tmp) for i in range(2)]
        if any(job.wait() for job in P):raise ValueError('candidate regeneration')
        files=sorted(Path(tmp).glob('thirteen-excess-one-shape-*.jsonl'))
        if len(files)!=60:raise ValueError('uncolored support count')
        V={};count=0
        for f in files:
            with f.open() as lines:
                for line in lines:
                    q,s,d=canon(tuple((a,b,Fraction(w)) for a,b,w in json.loads(line)))
                    prior=V.setdefault(q,(s,d))
                    if prior!=(s,d):raise ValueError('unstable symmetry')
                    count+=1
        if count!=248048 or len(V)!=N:raise ValueError('candidate count',count,len(V))
        for i in range(0,len(R),31):
            d,stab,_=R[i:i+3];q=R[i+3:i+31]
            x=tuple((q[j]>>4,q[j]&15,Fraction(q[j+1],d)) for j in range(0,28,2))
            if V.pop(x,None)!=(stab,d):raise ValueError('candidate coverage',i//31)
        if V:raise ValueError('missing candidate',len(V))
    print('PASS regenerated all 248048 normalized fourteen-edge presentations')

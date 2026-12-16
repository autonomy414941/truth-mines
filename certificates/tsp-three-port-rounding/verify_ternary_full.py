"""Independent exact replay for the complete equal ternary-prism boundary law."""
from fractions import Fraction as F
from itertools import product,combinations,permutations
from lzma import decompress
from pathlib import Path
from sys import argv

p=Path(__file__).parent
T=[(1 if sum(h[:3])%2 else 2,h) for h in product((0,1),repeat=6) if sum(h[:3])%2==sum(h[3:])%2]
H=list(combinations(range(3),2))+list(combinations(range(3,6),2))
E=H+[(0,3),(1,4),(2,5)]
A=[]
for r in (0,1):
    for x in permutations(range(3)):
        Q=[i+3*r for i in x]+[i+3*(1-r) for i in x]
        A.append(tuple(T.index((s,tuple(h[i] for i in Q))) for s,h in T))
V=[(tuple(-int(h[i]!=h[i+3]) for s,h in T),F(-2,9)) for i in range(3)]
V.append((tuple(int(s==2) for s,h in T),F(1,3)))
V.extend((tuple(h[i] for s,h in T),F(4,9)) for i in range(6))

class Reader:
    def __init__(self,file):
        self.d=decompress((p/file).read_bytes());self.i=0
    def var(self):
        a=0;b=1
        while self.i<len(self.d):
            x=self.d[self.i];self.i+=1
            a+=(x&127)*b
            if x<128:return a
            b*=128
            if b>1<<64:raise ValueError('oversized varint')
        raise ValueError('missing certificate data')
P=Reader('ternary-boundary-orbits.xz')
W=Reader('ternary-interior-laws.xz')
if '--test-missing' in argv:W.d=W.d[:-1]
seen=set()
for i in range(11652):
    den=P.var()
    if not den:raise ValueError('zero boundary denominator',i)
    x=tuple(F(P.var(),den) for _ in T)
    if sum(x)!=1 or any(sum(a*b for a,b in zip(x,m,strict=True))>c for m,c in V):
        raise ValueError('boundary law',i)
    key=tuple(str(9*a) for a in x)
    if key!=min(tuple(key[j] for j in m) for m in A) or key in seen:
        raise ValueError('boundary orbit',i)
    seen.add(key)
    d,n=W.var(),W.var()
    if not d or not n:raise ValueError('empty lift',i)
    count=[0]*32;cost=[0]*9
    for _ in range(n):
        j,h,w=W.var(),W.var(),W.var()
        if j>=32 or h>=3**9 or not w:raise ValueError('lift code',i)
        Q=[]
        for _ in range(9):h,v=divmod(h,3);Q.append(v)
        Q.reverse()
        s,H0=T[j]
        r={0}
        if min(Q[6:])<1 or any(sum(k for e,k in zip(E,Q,strict=True) if v in e)%2!=H0[v] for v in range(6)):
            raise ValueError('lift parity',i)
        for _ in range(5):
            for e,v in zip(E,Q,strict=True):
                if v and r.intersection(e):r.update(e)
        if len(r)!=6:raise ValueError('internal connectivity',i)
        # The compressed unit parity is automatic from node parities,
        # since only the three prescribed units cross the column cut.
        if sum(Q[6:])%2!=s%2:raise ValueError('column parity',i)
        count[j]+=w
        cost=[a+b*w for a,b in zip(cost,Q,strict=True)]
    if any(F(v,d)!=w for v,w in zip(count,x,strict=True)) or any(9*c>(4 if j<6 else 12)*d for j,c in enumerate(cost)):
        raise ValueError('type weights or resource loads',i)
if P.i!=len(P.d) or W.i!=len(W.d):raise ValueError('trailing records')
print('PASS exact connected lifts at all 11652 ternary boundary orbit representatives')

if '--regenerate' in argv:
    from subprocess import run
    from tempfile import TemporaryDirectory
    from sys import executable
    from math import isqrt
    import json
    prime=1000003
    if any(prime%j==0 for j in range(2,isqrt(prime)+1)) or 11**11>=prime**2:
        raise ValueError('finite-field rank guarantee')
    with TemporaryDirectory() as tmp:
        run(['g++','-std=c++20','-O3',str(p/'ternary_clip_edges.cpp'),'-o',str(Path(tmp)/'ternary_clip_edges')],check=True)
        run([executable,'-E','-B','-O',str(p/'ternary_prism_vertices_exact_fast.py')],cwd=tmp,check=True)
        X=json.loads((Path(tmp)/'ternary-prism-vertices-09.json').read_text())
    if len(X)!=132972:raise ValueError('raw vertex count',len(X))
    K={min(tuple(x[j] for j in m) for m in A) for x in X}
    if K!=seen:raise ValueError('regenerated orbit keys')
    print('PASS regenerated all 132972 ternary boundary vertices')

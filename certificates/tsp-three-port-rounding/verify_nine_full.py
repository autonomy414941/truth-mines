"""Independent replay of every symmetry orbit and local certificate."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, lcm
from pathlib import Path
from subprocess import run
from sys import argv
from tempfile import TemporaryDirectory
import json

U={(3,4),(5,6),(7,8)}
P={0,1,2}
E=sorted(set(combinations(range(9),2))-U)
I={g:i for i,g in enumerate(E)}
symmetry=[p+tuple(v for pair,r in zip(q,flip) for v in pair[::1-2*r])
          for p in permutations(sorted(P)) for q in permutations(sorted(U))
          for flip in product(range(2),repeat=3)]
action=[tuple(I[min(a[i],a[j]),max(a[i],a[j])] for i,j in E) for a in symmetry]
def orbit(a):
    return {tuple(a[j] for j in order) for order in action}

def check_cert(C):
    for a,b,w in C['support']:
        if type(a) is not int or type(b) is not int or not 0<=a<b<9:
            raise ValueError('unordered or invalid edge')
    y={(a,b):F(w) for a,b,w in C['support']}
    if any(w<=0 or w>=1 for w in y.values()):raise ValueError('unit-free positive support')
    if len(y)!=len(C['support']) or not y.keys()<=I.keys():raise ValueError('certificate support')
    d=lcm(*(w.denominator for w in y.values()))
    if d not in (4,6,8) or d!=C['denominator']:raise ValueError('denominator')
    k=C['k']
    if type(k) is not int or k<=0 or not C['states']:raise ValueError('empty or invalid law')
    H=y|{g:F(1) for g in sorted(U)}
    mass=[0]*3
    load={g:0 for g in H}
    for z,s,w in C['states']:
        if z not in P or type(w) is not int or w<=0:raise ValueError('state mass')
        q=dict(zip(H,map(int,s),strict=True));R={0}
        for _ in range(9):
            for g,t in q.items():
                if t and R.intersection(g):R.update(g)
        if len(R)!=9:raise ValueError('connected',q)
        for i in range(9):
            if sum(t for g,t in q.items() if i in g)%2!=(i in P-{z}):raise ValueError('parity',i,q)
        for g,t in q.items():load[g]+=w*(2-t%2 if g in U else t)
        mass[z]+=w
    if mass!=[k]*3:raise ValueError('port masses')
    if any(t>4*k*H[g] for g,t in load.items()):raise ValueError('budget')
    return d,min(orbit(tuple(int(y.get(g,0)*d) for g in E)))

def check_vertex(d,a):
    H={g:w for g,w in zip(E,a) if w}|{g:d for g in U}
    G=[g for g in H if g not in U]
    if any(w<0 or w>d for w in a):raise ValueError('sign or upper bound')
    if gcd(d,*a)!=1 or d<1:raise ValueError('normalization')
    if any(sum(w for g,w in H.items() if j in g)!=d*(1 if j in P else 2) for j in range(9)):
        raise ValueError('degree')
    D=[[F(j in g) for g in G] for j in range(9)]
    for mask in range(1,256):
        cut=lambda g: ((mask>>g[0])^(mask>>g[1]))&1
        w=sum(v*cut(g) for g,v in H.items())
        b=d*(1 if 0<(mask&7)<7 else 2)
        if w<b:raise ValueError('cut')
        if w==b:D.append([F(cut(g)) for g in G])
    r=0
    for j in range(len(G)):
        i=next((i for i in range(r,len(D)) if D[i][j]),None)
        if i is None:continue
        D[r],D[i]=D[i],D[r]
        for i in range(r+1,len(D)):
            h=D[i][j]/D[r][j]
            if h:D[i]=[x-h*y for x,y in zip(D[i],D[r])]
        r+=1
    if r!=len(G):raise ValueError('not extreme')

cases=json.loads(Path(__file__).with_name('nine-slot-full-nonhalf.json').read_text())
if '--test-empty' in argv:
    cases[0]['k']=0
    cases[0]['states']=[]
C={check_cert(c) for c in cases}
if len(C)!=len(cases) or len(C)!=158:raise ValueError('certificate count')
if '--test-missing' in argv:C.remove(min(C))
with TemporaryDirectory() as tmp:
    path=Path(tmp)/'vertices.tsv'
    run([str(Path(argv[1]).resolve()),str(path)],check=True)
    V=set()
    for line in path.read_text().splitlines():
        d,*a=map(int,line.split())
        if len(a)!=33:raise ValueError('record length')
        V.add((d,tuple(a)))
hist=Counter(d for d,a in V)
if hist!={2:16680,4:38880,6:6912,8:288}:raise ValueError('labeled count',hist)
kinds=Counter(); all_orbits=Counter(); needed=set()
while V:
    d,a=next(iter(V))
    O=orbit(a)
    part={(d,b) for b in O}
    if not part<=V:raise ValueError('orbit not complete')
    V.difference_update(part)
    u=min(O)
    check_vertex(d,u)
    all_orbits[d]+=1
    if d==2:kinds['half']+=1
    elif d in u:kinds['contractible']+=1
    else:
        kinds['certified']+=1
        needed.add((d,u))
if needed!=C:raise ValueError('uncovered orbit or extraneous certificate',
                              len(needed-C),len(C-needed))
print('PASS 62760 labeled vertices',dict(sorted(all_orbits.items())),
      dict(sorted(kinds.items())),'and full robust coverage')

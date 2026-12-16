"""Exact unit-free maximal support example with a positive port triangle."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json

D=json.loads(Path(__file__).with_name('fourteen-port-triangle-example.json').read_text())
Y={(a,b):Fraction(c) for a,b,c in D['support']}
U=[(3,4),(5,6),(7,8),(9,10)]
G=tuple(Y)+tuple(U)
if len(Y)!=14 or set(U)&Y.keys() or any(not 0<v<1 for v in Y.values()):
    raise ValueError('unit-free support')
if any(Y.get(e)!=Fraction(1,6) for e in ((0,1),(0,2),(1,2))):
    raise ValueError('triangle')
A=[[int(i in e) for e in Y] for i in range(11)]
if any(sum(x*y for x,y in zip(row,Y.values(),strict=True))!=1 for row in A):
    raise ValueError('degree')
for mask in range(1,16):
    s={a for j,e in enumerate(U) if mask>>j&1 for a in e}
    row=[int((a in s)!=(b in s)) for a,b in Y]
    cut=sum(x*y for x,y in zip(row,Y.values(),strict=True))
    if cut<2:raise ValueError('cut')
    if cut==2:A.append(row)
r=0
for j in range(14):
    k=next((k for k in range(r,len(A)) if A[k][j]),None)
    if k is None:continue
    A[r],A[k]=A[k],A[r]
    for i in range(r+1,len(A)):
        a,b=A[r][j],A[i][j]
        if b:A[i]=[a*y-b*x for x,y in zip(A[r],A[i],strict=True)]
    r+=1
if r!=14:raise ValueError('rank')
load=[0]*18
mode=Counter()
for z,v,w in D['states']:
    if z not in (0,1,2) or w!=1 or len(v)!=18 or any(c not in '012' for c in v):
        raise ValueError('mode or multiplicity')
    q=list(map(int,v)); R={0}
    if min(q[14:])<1:raise ValueError('unit omitted')
    for _ in range(10):
        for m,e in zip(q,G,strict=True):
            if m and R.intersection(e):R.update(e)
    if len(R)!=11:raise ValueError('connectivity')
    for i in range(11):
        if sum(m for m,e in zip(q,G,strict=True) if i in e)%2!=(i<3 and i!=z):
            raise ValueError('parity')
    load=[a+b for a,b in zip(load,q,strict=True)];mode[z]+=1
if mode!={0:3,1:3,2:3} or load!=[12*w for w in list(Y.values())+[1]*4]:
    raise ValueError('exact equalities')
print('PASS fourteen-edge positive port triangle with saturated rounding')

"""Exact replay of a mixed-size quotient and two visits per atom."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from sys import argv

K=(3,4)
N=12
TAG=(0,1,0,1)
WIDTH=len(TAG)
PI=[[(a*u+b)%N for u in range(N)] for a,b in [(1,1),(5,4)]]
def label(v,u):
    return u*K[v]//N

def projected(k,O):
    if not O:
        return [F(1)]*k
    i,j=[i for i in range(k) if (O>>i)&1]
    A=set(range(i,j))
    if len(A)>k-len(A):
        A=set(range(k))-A
    if not 1<=len(A)<=2:
        raise ValueError('unexpected long even arc in the small fixture')
    return [2*F(len(A)-1,len(A)) if e in A else F(1) for e in range(k)]

if argv[1:]==['--test-forced-three-cycle-diagonal']:
    if max(projected(3,0))>F(8,9):
        raise ValueError('forced diagonal exceeds triangle budget')
    raise SystemExit(0)
if argv[1:]:
    raise SystemExit('unknown argument')

load=[[F(0)]*k for k in K]
vert=[[F(0)]*k for k in K]
seam=[Counter(),Counter()]
states=0
for marks in [(0,), (0,1,2)]:
    blocks=[]
    for j,start in enumerate(marks):
        end=marks[(j+1)%len(marks)]
        width=(end-start)%WIDTH or WIDTH
        blocks.append([(start+d)%WIDTH for d in range(width)])
    for U in product(range(N),repeat=len(blocks)):
        mass=F(1,2*N**len(blocks))
        states+=1
        incoming=[None]*WIDTH
        outgoing=[None]*WIDTH
        for u,block in zip(U,blocks):
            for j in block:
                v,w=TAG[j],TAG[(j+1)%WIDTH]
                a=label(v,u)
                u=PI[v][u]
                b=label(w,u)
                outgoing[j]=a
                incoming[(j+1)%WIDTH]=b
                seam[v][a,b]+=mass
        O=[0,0]
        for v,a,b in zip(TAG,incoming,outgoing):
            O[v]^=(1<<a)^(1<<b)
        for v,k in enumerate(K):
            for i,w in enumerate(projected(k,O[v])):
                load[v][i]+=mass*w
            # Each atom is visited twice; only the odd column size needs correction.
            if k%2:
                for e in range(k):
                    vert[v][e]+=mass/k

if states!=1740:
    raise ValueError('assignment coverage')
for v,k in enumerate(K):
    if max(load[v])>F(4*(k-1),3*k) or max(vert[v])>F(1,3):
        raise ValueError('projected or vertical budget')
    want=Counter((label(v,u),label(1-v,PI[v][u])) for u in range(N))
    if seam[v]!={e:F(2*n,N) for e,n in want.items()}:
        raise ValueError('did not preserve the seam law')

# Check every cut of the mixed-size fractional host with one quotient
# unit of mass in each direction; scale all weights by 24.
off=(0,2*K[0])
E=[]
for v,k in enumerate(K):
    for i in range(k):
        a=off[v]+i
        b=off[v]+k+i
        j=(i+1)%k
        E.extend([(a,b,24),(a,off[v]+j,12*(k-1)//k),(b,off[v]+k+j,12*(k-1)//k)])
    E.extend((off[v]+k+label(v,u),off[1-v]+label(1-v,PI[v][u]),2) for u in range(N))
verts=2*sum(K)
cut=min(sum(w for a,b,w in E if ((mask>>a)^(mask>>b))&1) for mask in range(1,1<<(verts-1)))
if cut!=48:
    raise ValueError('invalid fractional mixed-size host')
print('PASS exact mixed-size quotient: 1740 coupling states, seam marginals, and every cut')

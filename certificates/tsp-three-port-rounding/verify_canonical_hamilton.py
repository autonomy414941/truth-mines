"""Independent rational checks of the explicit two-Hamilton-path law."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations,product
from sys import argv

def edges(P):
    return [tuple(sorted((a,b))) for a,b in zip(P,P[1:])]

def construct(P,Q,corrupt=False):
    for A,B,s,t in [(P,Q,0,1),(Q,P,1,0)]:
        a,b=A[0],A[-1]
        if B.index(a)>B.index(b):
            B=B[::-1]
        k,l=B.index(a),B.index(b)
        c,d=B[0],B[-1]
        U=edges(B[:k+1]); M=edges(B[k:l+1]); V=edges(B[l:])
        An=edges(A)
        add=lambda z,w:tuple(sorted((z,w)))
        yield 1,An+U+[add(s,a if corrupt else b),add(t,c)],F(1,6)
        yield 1,An+V+[add(s,a),add(t,d)],F(1,6)
        for i,j in product((a,b),(c,d)):
            yield 0,An+M+[add(s,i),add(t,j)]*2,F(1,24)

def check(P,Q,corrupt=False):
    input2=Counter(edges(P)+edges(Q)+[(0,P[0]),(0,P[-1]),(1,Q[0]),(1,Q[-1])])
    count=Counter()
    load=Counter()
    labels=[Counter(),Counter()]
    core=set(P)
    common=set(edges(P))&set(edges(Q))
    for mode,E,p in construct(P,Q,corrupt):
        V=Counter(i for e in E for i in e)
        if {i for i,b in V.items() if b%2}!=({0,1} if mode else set()):
            raise ValueError('wrong output parity')
        if V[0]!=2-mode or V[1]!=2-mode:
            raise ValueError('terminal degree')
        M=Counter(E)
        if mode==0 and any(a<2 and b!=2 for (a,_),b in M.items()):
            raise ValueError('noncanonical terminal label')
        if not common<=M.keys() or not M.keys()<=input2.keys():
            raise ValueError('mandatory or unlisted edge')
        reach={0}
        while True:
            W=reach|{v for e in E if reach.intersection(e) for v in e}
            if W==reach:break
            reach=W
        if reach!=core|{0,1}:
            raise ValueError('disconnected state')
        count[mode]+=p
        for e,w in M.items():
            load[e]+=p*w
            if e[0]<2:labels[mode][e]+=p*w
    if count!={0:F(1,3),1:F(2,3)}:
        raise ValueError('wrong mode probability')
    if load!={e:F(2*w,3) for e,w in input2.items()}:
        raise ValueError('expected edge load')
    want={e:F(w,3) for e,w in input2.items() if e[0]<2}
    if labels!=[want,want]:
        raise ValueError('conditional label margins')

if argv[1:]==['--test-bad-parity']:
    check((2,3,4,5),(3,2,5,4),True)
    raise SystemExit(0)
if argv[1:]:raise SystemExit('unknown argument')
ncase=0
for n in range(2,8):
    P=tuple(range(2,n+2))
    for Q in permutations(P):
        check(P,Q)
        ncase+=1
if ncase!=5912:
    raise ValueError('verification coverage')
print('PASS explicit canonical two-path law for 5912 independent permutations')

from itertools import permutations,product
from random import Random

def ck(q,m):
    if not q:raise ValueError(m)
C=tuple(p for p in permutations(range(4))
        if all(p[2*a]//2!=p[2*a+1]//2 for a in range(2)))
ck(len(C)==16,'transverse cable count')

def check_cables(Z):
    q=len(Z);F=[];G=[]
    for P in Z:
        F.append([P[2*c]//2 for c in (0,1)])
        row=[None,None]
        for c,d in product(range(2),repeat=2):
            o=P[2*c+d];i=o//2;j=o%2
            ck(i==d^F[-1][c],'first coordinate')
            ck(row[i] in (None,j^c),'well-defined second coordinate')
            row[i]=j^c
        G.append(row)
    eps=[0]*q
    if q%2:eps[:3]=[1,1,1]
    for attempt in range(2):
        origin=[0]*q
        if attempt:origin[0]=1
        d=[origin[(i+1)%q]^origin[i-1]^(eps[i]&origin[i]) for i in range(q)]
        P=[]
        for i in range(q):
            u=[d[i]^(eps[i]&a)^1^G[i-1][a]^F[i][1^a] for a in range(2)]
            P.append(tuple(2*(1^a)+(b^u[a]) for a,b in product(range(2),repeat=2)))
        comp=[int(p==tuple(range(3,-1,-1))) for p in P]
        if sum(comp)%2==0: break
        if not all(comp):
            comp[comp.index(0)]=1
            break
    ck(sum(comp)%2==0,'complement phase')
    for rank in range(4):
        a=rank
        for p,z in zip(P,Z):a=z[p[a]]
        ck(a==rank,'singleton fixed')
    from itertools import combinations
    for R in combinations(range(4),2):
        B=set(R)
        for p,z,c in zip(P,Z,comp):
            B={p[a] for a in B}
            if c:B=set(range(4))-B
            B={z[a] for a in B}
        ck(B==set(R),'pair fixed')

for Z in product(C,repeat=3):check_cables(Z)
rng=Random(279445)
for q in range(4,25):
    for _ in range(64):check_cables([rng.choice(C) for _ in range(q)])
print('PASS all 4096 three-bundle wirings and longer phase compositions')

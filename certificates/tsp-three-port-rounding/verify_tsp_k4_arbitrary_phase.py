from array import array
from itertools import permutations, product
import sys

def ck(q,m):
    if not q: raise ValueError(m)
I=bytes(range(8));N=40320
P=list(map(bytes,permutations(range(8))))
PI={p:i for i,p in enumerate(P)}
def matchings(V):
    if not V:
        yield ()
        return
    a=V[0]
    for b in V[1:]:
        for E in matchings([z for z in V if z not in (a,b)]):
            yield ((a,b),*E)
M=list(matchings(list(I)))
MI={p:i for i,p in enumerate(M)}
ck(len(M)==105,'matching universe')
def canon(p): return tuple(sorted(tuple(sorted(e)) for e in p))
def neighbor(M0):
    q=[0]*8
    for a,b in M0:q[a]=b;q[b]=a
    return q
NV=list(map(neighbor,M))
def allowed(a,b):
    # Alternating walk must visit every symbol in one cycle.
    V=set();j=0
    for _ in range(4):
        V.add(j);j=NV[a][j];V.add(j);j=NV[b][j]
    return len(V)==8 and j==0
A=[[j for j in range(len(M)) if allowed(i,j)] for i in range(len(M))]
ck({len(J) for J in A}=={48},'allowed degrees')
h=MI[((0,1),(2,3),(4,5),(6,7))]
k=MI[((0,7),(1,2),(3,4),(5,6))]
def forms(E):
    out=[]
    for t in product(range(2),repeat=4):
        q=list(I)
        for (a,b),s in zip(E,t):
            if s:q[a],q[b]=q[b],q[a]
        out.append(bytes.maketrans(I,bytes(q)))
    return out
H=list(map(forms,M))
def advance(R,j):return {p.translate(t) for p in R for t in H[j]}
B=advance(advance({I},h),k)
ck(len(B)==256,'two layers')
def orbits(E):
    Q=array('H',[65535])*N
    for i,p in enumerate(P):
        if Q[i]!=65535:continue
        for t in E:Q[PI[p.translate(t)]]=i
    return Q
def image(p,E):return MI[canon((p[a],p[b]) for a,b in E)]
stabilizer=[[image(p,E) for E in M] for p in P
            if image(p,M[h])==h and image(p,M[k])==k]
ck(len(stabilizer)==8,'stabilizer')
def choices(last,G):
    for i in A[last]:
        if all(g[i]>=i for g in G):
            yield i,[g for g in G if g[i]==i]
u3=u4=u5=N
n3=n4=n5=0
C={}
for i,G in choices(k,stabilizer):
    R=advance(B,i)
    u3=min(u3,len(R));n3+=1
    for j,G0 in choices(i,G):
        T=advance(R,j)
        u4=min(u4,len(T));n4+=1
        labels=[PI[p] for p in T]
        for l,_ in choices(j,G0):
            if l not in C:C[l]=orbits(H[l])
            r=16*len(set(map(C[l].__getitem__,labels)))
            u5=min(u5,r);n5+=1
ck((n3,n4,n5)==(13,355,14506),'coverage')
ck((u3,u4,u5)==(2576,16640,37856) and u3+u5>N,'minimum reachability')
print('PASS arbitrary winding-four phase closure from eight factors',n5,u3,u5)

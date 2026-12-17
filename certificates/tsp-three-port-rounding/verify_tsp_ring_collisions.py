from itertools import product
from fractions import Fraction as F

def ck(p,m):
    if not p: raise ValueError(m)

def run(q, cable, collision):
    N=4*q; E={}; X={}; P={}; Coll={i for i in range(q) if collision>>i&1}
    R=[i for i in range(q) if i not in Coll]
    def add(e,u,v,x): E[e]=(u,v); X[e]=x; return e
    def mark(i,j): return (i,j)
    def v(i,j,s): return 4*i+2*(j if i not in Coll else 0)+s
    for i in range(q):
        if i in Coll:
            P[i]=[add((i,2),v(i,0,0),v(i,0,1),F(1))]
        else:
            for j in (0,1): add(mark(i,j),v(i,j,0),v(i,j,1),F(1,2))
            for s in (0,1):
                a=N;N+=1
                P[i,s]=[add((i,2,s,0),v(i,0,s),a,F(1)),
                        add((i,2,s,1),a,v(i,1,s),F(1))]
    def seam(i,s): return (i,3,s)
    for i,s in product(range(q),range(2)):
        add(seam(i,s),v(i,1,s),v((i+1)%q,0,s^((cable>>i)&1)),F(1,2))
    used={j for e in E for j in E[e]}
    law=[]
    want=(cable.bit_count()+len(Coll))%2
    if len(R)>=2:
        special=[({R[j]} if want else {R[j],R[(j+1)%len(R)]},None,None)
                 for j in range(len(R))]
    elif len(R)==1:
        special=[(set(R),None,None)] if want else [(set(),None,i) for i in sorted(Coll) if (i+1)%q in Coll]
    else:
        special=[(set(),c,i) for i in range(q) for c in (i,(i+1)%q)] if want else [(set(),None,None)]
    for defect, wrong, anchor in special:
        f=F(1,len(special))
        omissions=list(range(q)) if anchor is None else [anchor]
        for omit in omissions:
            U=[seam(i,s) for i,s in product(range(q),range(2)) if i!=omit]
            ends={omit,(omit+1)%q}
            for i in range(q):
                if i in Coll: U+=P[i]*(1 if i in ends else 2)
                else: U+=P[i,0]+P[i,1]
            if omit not in Coll:U.append(mark(omit,1))
            if (omit+1)%q not in Coll:U.append(mark((omit+1)%q,0))
            law.append((f/F(3*len(omissions)),U))
        for side, arc in product(range(2),repeat=2):
            U=[];a=side
            for i in range(q):
                if i in Coll:
                    b=a^(i!=wrong)
                    U+=P[i]*(1 if a!=b else 2)
                elif i not in defect:
                    b=a
                    U+=P[i,1-a]+2*P[i,a][1:]+[mark(i,0),mark(i,1)]
                else:
                    b=1-a
                    U+=(P[i,a]+2*P[i,b]+[mark(i,1)] if not arc else
                        P[i,b]+2*P[i,a]+[mark(i,0)])
                U.append(seam(i,b)); a=b^((cable>>i)&1)
            ck(a==side,'closure')
            law.append((f/F(6),U))
    use={e:F(0) for e in E}
    for w,U in law:
        d=[0]*N;A=[set() for _ in d]
        for e in U:
            a,b=E[e];d[a]+=1;d[b]+=1
            A[a].add(b);A[b].add(a);use[e]+=w
        Q=[0];seen={0}
        for a in Q:
            for b in A[a]-seen:seen.add(b);Q.append(b)
        ck(used==seen and all(z%2==0 for z in d),'Euler law')
    ck(sum(w for w,_ in law)==1 and all(z<=F(4,3)*X[e] for e,z in use.items()),(q,cable,collision,sum(w for w,_ in law),[(e,z,X[e]) for e,z in use.items() if z>F(4,3)*X[e]]))

n=0
for q in range(3,7):
    for C,M in product(range(1<<q),repeat=2):
        run(q,C,M);n+=1
print('PASS ring collision laws',n)

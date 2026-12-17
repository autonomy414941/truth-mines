"""Independently regenerate the weighted TC and metric carrier witnesses."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product


def check(ok, message):
    if not ok:
        raise ValueError(message)


def tc():
    duads = list(combinations(range(6),2))
    synthemes = [S for S in combinations(range(15),3)
                 if len({v for j in S for v in duads[j]})==6]
    E = sorted((v,i+15) for i,S in enumerate(synthemes) for v in S)
    A = [[(u^v^w,j) for j,(u,v) in enumerate(E) if w in (u,v)] for w in range(30)]
    x = [2]*len(E)
    R = [0,15,9,26,3,24,13,16]
    for i,j in enumerate(R):
        x[E.index(tuple(sorted((j,R[(i+1)%8]))))] += 1 if i%2==0 else -1
    check(Counter(x)=={1:4,2:37,3:4}, 'perturbation values')
    for v in range(30):
        check(sum(x[j] for _,j in A[v])==6,'subtour degrees')
    counts=Counter()
    def visit(i,mask,M):
        if i<15:
            for v,j in A[i]:
                if not mask>>v&1:visit(i+1,mask|(1<<v),M|{j})
            return
        Z={}
        k=0
        for v in range(30):
            if v in Z:continue
            Z[v]=k
            Q=[v]
            for t in Q:
                for u,j in A[t]:
                    if j not in M and u not in Z:
                        Z[u]=k
                        Q.append(u)
            k+=1
        check(k in (1,2),'too many factor cycles')
        if k==2:
            C=[j for j in M if Z[E[j][0]]!=Z[E[j][1]]]
            check(len(C)>=10,'contraction cut')
            check(sum(x[j]>=2 for j in C)>=6,'weighted connector budget')
        counts[k]+=1
    visit(0,0,set())
    check(counts=={1:144,2:144},'matching census')
    H=[0,16,10,23,2,21,5,24,13,19,1,20,8,26,3,25,11,22,7,29,9,15,14,18,6,28,4,27,12,17]
    check(len(set(H))==30 and all(tuple(sorted((v,H[(i+1)%30]))) in E for i,v in enumerate(H)),
          'Hamilton boundary witness invalid')
    V={v:j for j,v in enumerate(H)}
    masks=[(1<<V[u],1<<V[v]) for u,v in E]
    n=0
    for r in (2,4):
        for P in combinations(range(30),r):
            S=(1<<P[1])-(1<<P[0])
            if r==4:S|=(1<<P[3])-(1<<P[2])
            check(sum(z for z,(u,v) in zip(x,masks,strict=True) if bool(u&S)!=bool(v&S))>=6,
                  'perturbed subtour cut below two')
            n+=1
    check(n==27840,'cut replay count')
    print('PASS Tutte-Coxeter perturbation: 288 factors, 27840 subtour cuts')


def support_barrier():
    E=list(combinations(range(10),2))
    cheap={(i,5+i) for i in range(4)}
    A=[(0,3),(0,4),(1,4),(2,3),(2,4)]
    B=[(0,4),(1,3),(1,4),(2,3),(2,4)]
    J=A+[(i+5,j+5) for i,j in B]+list(cheap)+[(0,5),(1,6)]
    C=[(i,j) for i in range(3) for j in range(3,5)]
    K=C+[(i+5,j+5) for i,j in C]+[(i,i+5) for i in range(3)]
    def crosses(e,s):return (s>>e[0]&1)!=(s>>e[1]&1)
    def x(e):
        if e in cheap:return F(2,3)
        i,j=e
        return (F(1,2) if j%5==4 else F(5,18)) if i//5==j//5 else F(0)
    for s in range(1,512):
        check(min(sum(crosses(e,s) for e in L) for L in (J,K))>=3,'carrier upper witness')
        check(sum(x(e) for e in E if crosses(e,s))>=2,'capped subtour witness')
    for eps in (F(1,4),F(1,2)):
        def c(i,j):
            if i==j:return F(0)
            if i//5==j//5:return F(1)
            return 1-eps if tuple(sorted((i,j))) in cheap else 1+eps
        check(all(c(i,k)<=c(i,j)+c(j,k) for i,j,k in product(range(10),repeat=3)),'not a metric')
        check(sum(c(*e)*x(e) for e in E)==10-F(8,3)*eps,'capped cost')
        check(sum(c(*e) for e in J)==16-6*eps and sum(c(*e) for e in K)==15-3*eps,'carrier cost')
        H=[0,5,9,6,1,4,2,7,8,3]
        check(sum(c(i,H[(j+1)%10]) for j,i in enumerate(H))==10-4*eps,'Hamilton cost')
    print('PASS bounded-aspect projected support lower-bound witnesses')


if __name__ == '__main__':
    tc()
    support_barrier()

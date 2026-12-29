"""Exact word and exponent tests for the Wilson equation comparison."""
from fractions import Fraction as Q
from itertools import permutations
from collections import Counter
def check(c,*v):
    if not c:
        raise ArithmeticError(v)
def inv(z):
    return [(x,i,-s) for x,i,s in z[::-1]]
def simp(z):
    p=[]
    for w in z:
        if p and p[-1]==(w[0],w[1],-w[2]):
            p.pop()
        else:
            p.append(w)
    return p
def edge(x,i):
    check(not x & (1<<i))
    return [(x,i,1)]
def P(x,i,j):
    return (edge(x,i)+edge(x+(1<<i),j)+
            inv(edge(x+(1<<j),i))+inv(edge(x,j)))
def far(i,j,k):
    return edge(0,i)+P(1<<i,j,k)+inv(edge(0,i))
def words():
    for i,j,k in permutations(range(3)):
        q1,q2,q3=P(0,j,k),P(0,k,i),P(0,i,j)
        r1,r2,r3=far(i,j,k),far(j,k,i),far(k,i,j)
        check(not simp(q1+inv(r3)+q2+inv(r2+inv(q3)+r1)))
        # Each signed left derivative exposes P at the old positive tail.
        # Ad_{g} a against Im P equals a against Im(g^{-1} P g).
        p=q3
        for t,g in enumerate(([],edge(0,i),edge(0,j),[])):
            m=t+(p[t][2]<0)
            check(simp(p[m:]+p[:m])==simp(inv(g)+p+g))
    print('Bianchi and the 4 score transports checked in the edge free group')
def moments(m):
    c=Counter({0:1})
    for _ in range(m):
        prev=c.copy()
        for i,t in prev.items():
            c[i+1]-=t
    for k in range(m):
        check(not sum(i**k*t for i,t in c.items()))
    check(sum(i**m*t for i,t in c.items())>0)
    print('moment cancellations',m,dict(sorted(c.items())))
def exps():
    p=Q(5,28)
    H=Q(1,4)
    check(2*p+8*(p-H)<0)
    for n in (1,2,5,9,51,107,2048):
        r=p*n/(n+1)
        u=[2*r+8*(r-H),-Q(1,2)+Q(3,2)*r,
           -Q(1,2)+Q(7,2)*r-H/2,-Q(1,2)+4*r-H,
           -1+5*r,-Q(1,2)+2*r]
        check(max(u)<0)
    check(-Q(1,2)+p*Q(7,2)-H/2==0)
    print('b power threshold',p)
if __name__=='__main__':
    words(); moments(8); exps()

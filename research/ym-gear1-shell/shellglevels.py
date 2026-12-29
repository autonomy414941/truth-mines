"""Exact squared creation costs for the plaquette polynomial, and Wilson gap ceilings.
No random input. Python >=3.9, standard library only."""
from itertools import product
from collections import defaultdict, Counter
from math import factorial,prod
from fractions import Fraction as F

def mul(a,b):
    i,j=abs(a)-1,abs(b)-1
    u=a*b
    s=(-1 if u<0 else 1)
    if i==0 or j==0:return s*(1+i+j)
    if i==j:return -s
    return (s if (i+1)%3 == j%3 else -s)*(7-i-j)

def series(k,pad):
    # f = selected quaternion component on the product of four (1+Y) factors.
    # basis indices 1..4, plus zero for no variable
    p=defaultdict(F)
    for idx in product(range(5),repeat=4):
        a=1;y=[]
        for i,j in enumerate(idx):
            if j:a=mul(a,j);y.append(4*i+j-1)
        if abs(a)!=k:continue
        c=1 if a>0 else -1
        p[tuple(y)]+=c
        if pad:
            for i in range(4):p[tuple(sorted(y+[4*i]))]-=c
            for j in range(16):p[tuple(sorted(y+[j,j]))]-=F(c,2)
    cost=[F(0)]*7
    for t,v in p.items():
        cost[len(t)]+=v*v*prod(factorial(w) for w in Counter(t).values())
    return cost
if __name__=='__main__':
    for k in range(1,5):
        print(k,*series(k,False),'|',*series(k,True))


def need(p):
    if not p:raise ArithmeticError
def constants(b):
    H=9*b/4
    U=(2*H+4)*(H+5)/3
    c=U*(4+24/b+64/b**2+64/b**3)/b
    e=4*(2*H+4)/b+U*(48+160/b+624/b**2+1152/b**3+768/b**4)/b**2
    return c,e
def exp_lo(x):
    return sum(x**j/factorial(j) for j in range(48))
if __name__=='__main__':
    for k in range(1,5):
        need(series(k,False)==[int(k==1),4,24,64,64,0,0])
        need(series(k,True)==[int(k==1),4*int(k!=1),16+32*int(k==1),160,624,1152,768])
    # U0 convex on the positive axis and U1 decreasing.
    cut=F(12)
    for b,g in [(F(1),'8.073'),(F('1.1965'),'7.667'),(F('2.48'),'6.415'),(F(4),'5.956')]:
        u=max(constants(b)[0],*constants(cut))+1
        need(u<exp_lo(F(g)))
        print('b >=',float(b),'ratio denominator <=',float(u),'log loss <',g)
    v=constants(cut)[1]+1
    need(v<exp_lo(F('5.722')))
    print('b >= 12','ratio denominator <=',float(v),'log loss < 5.722')

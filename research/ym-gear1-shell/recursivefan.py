"""Exact finite geometry and inequalities in the recursive transport construction.
No samples or numerical transfer estimates are needed. Python >= 3.9."""
from collections import Counter
from math import isqrt
from fractions import Fraction as Q
from itertools import product
def need(t):
    if not t:raise ArithmeticError
def cut(n):
    r=isqrt(n)
    a=r+(r*r<n)
    r-=(r+1)%2
    m=(n-2*a)//r
    m-=(m-n)%2
    w=(n-m*r)//2
    d=2**(w.bit_length()-1)
    return r,m,w,d
def testcut(n):
    r,m,w,d=cut(n)
    need(n==m*r+2*w and d<=w<2*d)
    need(r%2==1 and m%2==n%2)
    need(r*r<=n<=(r+2)**2)
    need(1<=m and m*m<=4*n and n<=w*w<=9*n and w+r<=n)
    need(n*4//16<=d*d and m*w<=6*n)
def fan(w):
    d=2**(w.bit_length()-1)
    h=d//2
    E=Counter()
    for y,z,a in product(range(h),repeat=3):
        x=0
        u=v=0
        def straight(t):
            nonlocal x
            while x<t:
                E[x,u,v,0]+=1
                x+=1
        straight(1)
        s=1
        while s<d:
            need(x==s and u==y*s//d and v==z*s//d)
            straight(s+a*s//h)
            while u<y*2*s//d:
                E[x,u,v,1]+=1
                u+=1
            while v<z*2*s//d:
                E[x,u,v,2]+=1
                v+=1
            s*=2
            straight(s)
        straight(w)
        need((x,u,v)==(w,y,z))
    B=Counter()
    for (x,u,v,j),m in E.items():
        B[x]+=m
        if x>0:
            s=2**(x.bit_length()-1)
            need(m*s*s<=4*h**3)
    need(len(B)==w and max(B.values())<=3*h**3)
    f=sum(Q(m,h**3)**2 for m in E.values())
    need(f<=32)
    print("lead",w,h**3,"routes, squared load",f)
def exponents():
    # Maximum increase in powers of log b at one recursive level.
    # Prior H grows by 500. Normal changes always have exponent 60.
    c=60
    straight=2
    lead=straight+2
    step=c+2
    cross=2*max(step,lead)+2
    normal_error=3+2*c
    B=max(8,normal_error,cross)
    C=max(2,c+3,8)
    need(B+4<500 and C+4<500)
    # For log L >= 1: k <= 4 log L, log(16)<3.
    need(3*5<20 and (4+1)*500<3000)
    # factor sqrt(n/b) at the top, coefficient of log(L)^2
    need(3000*2+200<10**6//2)
    need(4*(64+16*16**2)<=16**4)
    # 16^2 growth ratio in the squared-gradient recurrence
    need(4*16<16**2)
    print("growth budgets",B,C)
if __name__=="__main__":
    for n in range(256,200001):
        testcut(n)
    for k in [1,2,4,8,16,32,64,128]:
        t=2**(2**k) if k<=16 else 10**(32*k)
        for n in (t*t+x for x in [-3,-1,0,1,2*t,2*t+1,5*t+7,10*t]):
            if n>=256:testcut(n)
    for w in [16,19,31,32,51,63]:fan(w)
    exponents()

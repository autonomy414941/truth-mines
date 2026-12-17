#!/usr/bin/env python3
"""Certify the normalized Fenchel bound for general fairly margined g."""
from math import isqrt

S=1<<44
def c(n,d=1):return n*S//d,-(-n*S//d)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
    t=[u*v for u in a for v in b]
    return min(t)//S,-(-max(t)//S)
def powi(x,k):
    a=c(1)
    for _ in range(k):a=mul(a,x)
    return a
def sqrt(a):return isqrt(a[0]*S),isqrt(a[1]*S)+1
def icbrt(n):
    if not n:return 0
    x=1<<((n.bit_length()+2)//3)
    while True:
        y=(2*x+n//(x*x))//3
        if y>=x:return x
        x=y
def cb(a):return icbrt(a[0]*S*S),icbrt(a[1]*S*S)+1
def mins(a,b):return min(a[0],b[0]),min(a[1],b[1])

one=c(1);s=c(39,50);M=c(2,5)
cp,co,ce=c(942,1000),c(975,1000),c(742,1000)
D=c(386,1000);rho=c(484,1000)
boxes=[(0,S,0,S,0)]
count=split=0
floor=S
while boxes:
    xl,xu,ul,uu,g=boxes.pop()
    x=(xl,xu);w=sub(one,x);u=(ul,uu);v=sub(one,u)
    pe=mul(powi(cp,2),mul(sqrt(sqrt(x)),sqrt(sqrt(u))))
    po=mul(powi(cp,3),mul(sqrt(sqrt(w)),sqrt(sqrt(v))))
    re=mul(powi(co,2),mul(powi(sqrt(sqrt(sqrt(x))),3),sqrt(sqrt(sqrt(u)))))
    ro=mul(powi(co,3),mul(powi(sqrt(sqrt(sqrt(w))),3),sqrt(sqrt(sqrt(v)))))
    te=mul(powi(ce,2),mul(cb(x),sqrt(cb(u))))
    to=mul(powi(ce,3),mul(cb(w),sqrt(cb(v))))
    i2=mins(c(730,1000),add(mul(pe,add(powi(re,2),powi(ro,2))),
                              mul(c(2),mul(po,mul(re,ro)))))
    t3=mins(c(68,1000),add(powi(te,3),mul(c(3),mul(te,powi(to,2)))))
    i3=add(mul(c(566,1000),w),mul(c(472,1000),x))
    t4=add(mul(powi(D,3),w),mul(powi(D,4),x))
    gain=sub(mul(c(6),s),mul(c(3,2),powi(s,2)))
    for term in [mul(c(9),mul(powi(rho,3),w)),mul(mul(c(6),M),t3),
                 mul(mul(mul(c(9),s),M),i2),mul(mul(mul(c(6),s),powi(M,2)),i3),
                 mul(mul(c(3,2),powi(M,2)),t4),
                 mul(mul(c(3,2),s),powi(M,3)),mul(mul(c(1,2),powi(s,3)),M)]:
        gain=sub(gain,term)
    if gain[0] > c(1,1000)[1]:
        count+=1;floor=min(floor,gain[0])
        continue
    if g==26:raise SystemExit(f"FAIL box {x},{u},{gain}")
    if xu-xl>=uu-ul:
        m=(xl+xu)//2
        boxes.extend([(xl,m,ul,uu,g+1),(m,xu,ul,uu,g+1)])
    else:
        m=(ul+uu)//2
        boxes.extend([(xl,xu,ul,m,g+1),(xl,xu,m,uu,g+1)])
    split+=1
print(f"PASS: {count} boxes, {split} splits; minimum normalized margin >= {floor}/{S}")

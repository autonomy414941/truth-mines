#!/usr/bin/env python3
"""Certify the normalized Fenchel bound without marginal restrictions."""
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

one=c(1);s=c(57,40);M=c(13,50)
rho=c(484,1000);Q=c(386,1000)
stack=[(0,S,0)]
count=0
floor=S
while stack:
    lo,hi,g=stack.pop()
    x=lo,hi
    w=sub(one,x)
    cubic=mul(add(add(c(996,1000),mul(c(7263,1000),s)),mul(c(1,2),powi(s,3))),w)
    cubic=add(cubic,add(mul(c(514,100),mul(sqrt(x),powi(cb(w),2))),mul(c(54,1000),x)))
    i3=add(mul(c(824,1000),x),mul(c(687,1000),w))
    t4=add(mul(Q,x),mul(powi(Q,2),w))
    gain=sub(mul(c(6),s),mul(c(3,2),powi(s,2)))
    gain=sub(gain,mul(c(9),add(mul(rho,x),mul(powi(rho,3),w))))
    gain=sub(gain,mul(M,cubic))
    gain=sub(gain,mul(mul(mul(c(6),s),powi(M,2)),i3))
    gain=sub(gain,mul(mul(c(3,2),powi(M,2)),t4))
    gain=sub(gain,mul(mul(c(3,2),s),powi(M,3)))
    if gain[0]>c(1,1000)[1]:
        count+=1
        floor=min(floor,gain[0])
        continue
    if g==24: raise SystemExit(f"FAIL: {x},{gain}")
    m=(lo+hi)//2
    stack.extend([(lo,m,g+1),(m,hi,g+1)])
print(f"PASS: {count} intervals; margin >= {floor}/{S}")

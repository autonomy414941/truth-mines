#!/usr/bin/env python3
"""Certify the role-sensitive Fenchel bound for arbitrary marginals."""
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

def div(a,b):
    if b[0]<=0:raise ValueError("nonpositive denominator")
    return min(u*S//v for u in a for v in b),max(-(-u*S//v) for u in a for v in b)
def sq(a):return mul(a,a)
def pow32(a):return mul(a,sqrt(a))
def iroot(x,k):
    if not x:return 0
    y=1<<((x.bit_length()+k-1)//k)
    while True:
        q=((k-1)*y+x//y**(k-1))//k
        if q>=y:return y
        y=q
def fract(a,m,n):
    lo=iroot(max(0,a[0])**m*S**(n-m),n)
    hi=iroot(max(0,a[1])**m*S**(n-m),n)+1
    return lo,hi

one=c(1);a=c(31,20);b=c(9,10);M=c(33,100)
A=(c(18350,100000)[0],c(18351,100000)[1])
Alo=(A[0],A[0]);Ahi=(A[1],A[1])
R=c(484,1000);Rlo=c(48316,100000)
boxes=[(0,S,0,S,0)]
count=0
low=S
while boxes:
    xl,xu,tl,tu,g=boxes.pop()
    x=xl,xu;w=sub(one,x)
    t=tl,tu
    def zmax(A,x):
        return div(sq(A),add(sub(one,x),mul(A,x)))
    z=mul(t,(zmax(Alo,(xl,xl))[0],zmax(Ahi,(xu,xu))[1]))
    u=div(mul(z,x),A)
    v=(max(0,S-u[1]),min(S,S-u[0]))
    if z[0]>0:
        d=sub(w,div(mul(powi(A,3),v),z))
        y=max(0,div(d,sub(one,A))[0])
    else:y=0
    # y is a lower bound on the degree-two weighted fraction.
    # Positive pair credit is safe even if the lower bound is zero.
    P=mul(c(9),mul(add(powi(R,3),sq(Rlo)),(y,y)))
    K=add(mul(sq(a),x),mul(sq(b),w))
    gain=sub(mul(c(6),add(mul(a,x),mul(b,w))),mul(c(3,2),K))
    gain=add(sub(gain,mul(c(9),add(mul(R,x),mul(powi(R,3),w)))),P)
    cub=mul(c(6),mul(sqrt(z),pow32(w)))
    cub=add(cub,mul(mul(c(9),b),mul(fract(z,3,64),mul(mul(w,fract(w,3,64)),fract(v,29,64)))))
    cub=add(cub,mul(mul(c(1,2),powi(b,3)),w))
    mix=mul(fract(z,1,6),mul(sqrt(x),mul(powi(cb(w),2),cb(v))))
    cub=add(cub,add(mul(c(584,100),mix),mul(c(813,1000),x)))
    gain=sub(gain,mul(M,cub))
    i3=mul(fract(z,13,128),sqrt(add(mul(c(974,1000),mul(sq(a),u)),
                                  mul(c(949,1000),mul(sq(b),v)))))
    gain=sub(gain,mul(mul(c(6),sq(M)),i3))
    gain=sub(gain,mul(mul(c(3,2),sq(M)),fract(z,17,32)))
    i4=mul(fract(K,1,21),fract(add(mul(sq(a),u),mul(sq(b),v)),19,42))
    gain=sub(gain,mul(mul(c(3,2),powi(M,3)),i4))
    gain=sub(gain,c(48,10000))
    if gain[0]>c(1,1000)[1]:
        count+=1
        low=min(low,gain[0])
        continue
    if g==25:raise SystemExit(f"FAIL: {x} {t} {gain}")
    if xu-xl>=tu-tl:
        m=(xl+xu)//2;boxes.extend([(xl,m,tl,tu,g+1),(m,xu,tl,tu,g+1)])
    else:
        m=(tl+tu)//2;boxes.extend([(xl,xu,tl,m,g+1),(xl,xu,m,tu,g+1)])
print(f"PASS: {count} boxes; margin >= {low}/{S}")

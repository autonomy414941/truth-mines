#!/usr/bin/env python3
"""Outward-rounded two-dimensional check for an unbalanced graph."""
from math import isqrt

S=1<<44
def c(n,d=1):return (n*S//d,-(-n*S//d))
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def sub(a,b):return (a[0]-b[1],a[1]-b[0])
def mul(a,b):
    w=[u*v for u in a for v in b]
    return (min(w)//S,-(-max(w)//S))
def div(a,b):
    if b[0]<=0: raise ValueError()
    return (min(u*S//v for u in a for v in b),
            max(-(-u*S//v) for u in a for v in b))
def sq(a):return mul(a,a)
def sqrt(a):return (isqrt(max(0,a[0])*S),isqrt(max(0,a[1])*S)+1)
def icbrt(n):
    if not n:return 0
    x=1<<((n.bit_length()+2)//3)
    while True:
        y=(2*x+n//(x*x))//3
        if y>=x:return x
        x=y
def cbrt(a):return (icbrt(max(0,a[0])*S*S),icbrt(max(0,a[1])*S*S)+1)
def pow32(a):return mul(a,sqrt(a))
def pos(a):return (max(0,a[0]),max(0,a[1]))
def mn(a,b):return (min(a[0],b[0]),min(a[1],b[1]))
one=c(1); a=c(9,5); b=c(4,5); rho=(c(48316,100000)[0],c(48317,100000)[1])
A=(c(18350,100000)[0],c(18351,100000)[1]); theta=c(887,1000)
B=C=0
stack=[(0,c(343,1000)[1],0,S,0)]
minimum=S
while stack:
    xl,xu,yl,yu,g=stack.pop()
    x=(xl,xu);y=(yl,yu); m=mul(x,y); d=mul(x,sub(one,y)); v=sub(one,m)
    if m[0]>c(121,625)[1] or d[0]>mul(A,v)[1]:continue
    m=(m[0],min(m[1],c(121,625)[1]))
    d=(d[0],min(d[1],mul(A,v)[1]))
    v=sub(one,m)
    # Nonconstant even-degree mass <= A^2*(1-m). The remaining
    # odd-degree mass has degree-one contribution >= d_o-A^3*(1-m).
    if xl>0:
        R2=div(mul(sq(A),v),x)
        R3=div(mul(add(sq(A),mul(sq(A),A)),v),x)
        e=mn(sub(one,y),R2)
        low=pos(sub(sub(one,y),R3))
    else:
        e=sub(one,y);low=(0,c(1)[1])
    t2=sub(add(mul(rho,y),mul(mul(sq(rho),rho),e)),mul(sq(rho),low))
    # I_f/x and mu*E t3(f)/x.
    i_all=pow32(add(mul(y,cbrt(x)),mul(theta,mul(sq(cbrt(sub(one,y))),cbrt(v)))))
    i_mean=add(mul(m,y),mul(add(mul(c(3),mul(m,rho)),sqrt(mul(m,d))),sub(one,y)))
    I=add(mul(b,i_all),i_mean)
    # Bound the possible extra cube from positive clipping.
    M=add(b,sqrt(m))
    clamp=pos(sub(M,one))
    clip=div(mul(c(1,4),mul(sq(clamp),clamp)),sq(M))
    gain=mul(c(6),add(mul(a,y),mul(b,sub(one,y))))
    cost=add(add(mul(c(2),I),mul(c(9),t2)),c(351,2000))
    cost=add(cost,mul(add(c(3,2),clip),add(mul(sq(a),y),mul(sq(b),sub(one,y)))))
    err=sub(gain,cost)
    if err[0]>c(1,100)[1]:
        B+=1
        minimum=min(minimum,err[0])
        continue
    if g==24:raise SystemExit(f"unclosed interval: {x} {y} {err}")
    if (xu-xl)*3>=yu-yl:
        z=(xl+xu)//2
        stack.extend([(xl,z,yl,yu,g+1),(z,xu,yl,yu,g+1)])
    else:
        z=(yl+yu)//2
        stack.extend([(xl,xu,yl,z,g+1),(xl,xu,z,yu,g+1)])
    C+=1
print(f"PASS: {B} certified boxes, {C} splits, margin >= {minimum}/{S}")

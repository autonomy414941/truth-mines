"""Bidirectional SU(2) evolution. Needs shell192.py and python-flint."""
from shell192 import (R,ctx,sq,sc,sub,add,unit,trig,mul,turn,inv,nxt,zcheck,product,I,pairs)
from functools import lru_cache
ctx.prec=235
J=(1,2,3)
def shift(x,i,t=1):return nxt(x,i-1,t)
one=(R(1),R(0),R(0),R(0))
zero=one[1:]
def prop(tau):
    @lru_cache(None)
    def A(x,i):
        s,v,w=x
        return sc(tau,{1:zero,2:(s*v,w+v,1+s),3:(s-w,s*v*v,w**3)}[i])
    def B(x,i):
        s,v,w=x
        return sc(tau,{1:(v+1,w,v*w),2:(w,s*v,1),3:(v,v+1,s+w*w)}[i])
    def initial(x,j,back):
        if back:return turn(inv((1,*A(x,j))),B(x,j))
        return sc(1+sq(A(x,j)),B(x,j))
    def source(x):
        return add(*(sub(initial(shift(x,j,-1),j,True),initial(x,j,False))
                     for j in (2,3)))
    @lru_cache(None)
    def E(t,x,i):
        if t:
            return (add(E(t-1,x,i),F(t,x,i)) if t>0
                    else sub(E(t+1,x,i),F(t+1,x,i)))
        if i!=1:return initial(x,i,False)
        if x[0]==0:return B(x,1)
        if x[0]>0:return add(E(0,shift(x,1,-1),1),source(x))
        y=shift(x,1,1)
        return sub(E(0,y,1),source(y))
    @lru_cache(None)
    def U(t,x,i):
        if not t:return unit((1,*A(x,i)))
        if t>0:return mul(trig(E(t-1,x,i)),U(t-1,x,i))
        return mul(inv(trig(E(t,x,i))),U(t+1,x,i))
    @lru_cache(None)
    def M(t,x,i,j):
        return mul(mul(U(t,x,i),U(t,shift(x,i),j)),
                   inv(mul(U(t,x,j),U(t,shift(x,j),i))))[1:]
    def F(t,x,i):
        def pair(j):
            y=shift(x,j,-1)
            return sub(M(t,x,i,j),turn(inv(U(t,y,j)),M(t,y,i,j)))
        return add(*(pair(j) for j in J if j!=i))
    def edge(x,i):
        return U(x[0],x[1:],i) if i else one
    def plaquette(x,i,j,s):
        b=nxt(x,i)
        def leg(y):return edge(y,j) if s==1 else inv(edge(nxt(y,j,-1),j))
        return mul(mul(edge(x,i),leg(b)),inv(mul(leg(x),edge(nxt(x,j,s),i))))
    return plaquette
if __name__=='__main__':
    p=prop(R('1e-5'))
    c=0
    m=R(0)
    for x in product(range(-3,4),range(-1,2),range(-1,2),range(-1,2)):
        for i in I:
            u=[p(x,i,j,s) for j in I if j!=i for s in (-1,1)]
            zcheck(add(*(q[1:] for q in u)))
            assert all(q[0]>R('.999') for q in u)
            for q in u:
                if sq(q[1:])>m:m=sq(q[1:])
            c+=1
    o=(0,)*4
    a,b=p(o,0,1,1),p(o,0,2,1)
    comm=sq(sub(mul(a,b),mul(b,a))).sqrt()
    assert comm>R('1e-11')
    print(c,'full six-face checks, sample peak',m.sqrt(),'commutator',comm)

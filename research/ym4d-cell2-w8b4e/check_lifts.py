"""Exact loads and normal derivatives for changing a Wilson endpoint frame."""
from collections import Counter
from fractions import Fraction as F
from math import log2,sqrt
import numpy as np
from line_lab import norm,su,star,inner
from check_grouped_chain import polar,random_near

rng=np.random.default_rng(60815)


def need(ok,*data):
    if not ok:
        raise ArithmeticError(data)


def profile(r,n,p):
    # Start at a uniform index in [0,r) and end at an independent
    # one in [0,n), use positions p and 2p.
    before=Counter()
    after=Counter()
    swept=Counter()
    for i in range(r):
        for j in range(n):
            a=i if p==1 else ((n-p)*i+p*j)//n
            c=((n-2*p)*i+2*p*j)//n
            need(abs(a-c)<=2*p)
            before[a]+=1
            after[c]+=1
            for k in range(min(a,c),max(a,c)):
                swept[k]+=1
    f=lambda D:{k:F(v,r*n) for k,v in D.items()}
    return f(before),f(after),f(swept)


def dot(A,B):
    return sum(v*B.get(k,0) for k,v in A.items())


def exact(r,n,square):
    # Enumerate squared loads for a rising lead. With two varying
    # horizontal coordinates they turn at the same random height,
    # the first coordinate before the second.
    total=F(1,r**2) if square else F(1,r)
    p=1
    while p<n:
        x,y,h=profile(r if square else 1,n,p)
        X,Y,H=dot(x,x),dot(y,y),dot(h,h)
        z=dot(x,y)
        if square:
            cost=H*(X+Y)/p
            for j in range(1,p+1):
                cost+=((p-j)**2*X**2+j*j*Y**2+2*j*(p-j)*z**2)/p**2
            need(cost<=F(250*p,(p+r)**2))
        else:
            # The second coordinate remains the independent row index.
            cost=H/p
            for j in range(1,p+1):
                cost+=((p-j)**2*X+j*j*Y+2*j*(p-j)*z)/p**2
            cost/=r
            need(cost<=F(30,r))
        total+=cost
        p*=2
    return total


def flow():
    tested=0
    for r in (2,4,8,16,32,64):
        c=exact(r,r,False)
        need(c<=F(int(20+20*log2(r)),r))
        # The row-to-square construction ends at a uniform middle
        # height in the first axis and the original uniform coordinate
        # in the second. The descending leg has load 1/r.
        need(c+F(1,r)>0)
        for n in (r,2*r,4*r):
            s=exact(r,n,True)+F(1,n)
            need(s<=F(80,r))
            tested+=1
    # Going straight up before spreading from a row costs one.
    r=64
    c=exact(r,r,False)+F(1,r)
    need(1.>c*2,c)
    print(tested,"square-to-square flows and row leads; straight/spread",float(1/c))


def bridge(a,b,P):
    return polar(np.mean(star(a)[:,None,:,:]@P@b[None,:,:],axis=(0,1)))


def angles(x,dx):
    return (star(x)@dx).mean(0)


def rotations():
    # Every path agrees with the corresponding end frames up to a
    # prescribed perturbation. A common gauge at a corner acts on
    # the right of the frame. The leading two rotations have opposite
    # signs at the two ends of a transfer.
    maximum=0.
    trials=0
    for d,f in ((3,7),(8,8),(11,19)):
        for _ in range(40):
            a=su(rng.normal(size=(d,4)))
            b=su(rng.normal(size=(f,4)))
            da,db=su(rng.normal(size=(d,4))),su(rng.normal(size=(f,4)))
            da=da-star(da)
            db=db-star(db)
            q=su(rng.normal(size=4))
            p=random_near((d,f),10**rng.uniform(-4,-1))
            P=a[:,None]@q@p@star(b[None,:])
            R=bridge(a,b,P)
            eps=max(norm(w-np.eye(2)) for row in p for w in row)
            h=1.e-5
            def moved(t):
                return bridge(a@polar(np.eye(2)+da*t),b@polar(np.eye(2)+db*t),P)
            der=(moved(h)-moved(-h))/(2*h)
            pred=-da.mean(0)@R+R@db.mean(0)
            maximum=max(maximum,norm(der-pred)/eps)
            need(norm(der-pred)<12*eps+1.e-8)
            A,B=su(rng.normal(size=(2,4)))
            need(norm(bridge(a@A,b@B,P)-star(A)@R@B)<1.e-10)
            trials+=1
    # If one uses a different endpoint measure, a nonzero common
    # first-order term remains even with no path error.
    e=su(np.eye(4))[1]
    tangent=np.stack([e,-e])
    need(norm(tangent.mean(0))==0 and norm(tangent[0])>.9)
    print(trials,"bridge differentials, max scaled residual",round(maximum,7))


def scheme():
    # Auxiliary paths may use an edge twice. A set indicator without
    # multiplicity would miss four in squared first derivative cost.
    h=1.e-5
    need(abs(((1+h)**2-(1-h)**2)/(2*h)-2)<1.e-9)
    # Balanced exponent from widths b^rho: 1/(rb)+r^2/b^2.
    for a in range(1,100):
        r=F(a,100)
        need(min(1+r,2-2*r)<=F(4,3))
    # One horizontal path with turns is a simple coarse walk, but
    # its row slabs can touch in the radius-one expanded support.
    for n in range(1,32):
        labels=[(i,i) for i in range(n)]+[(i,i+1) for i in range(n)]
        for x,y in labels:
            need(sum(abs(i-x)<=2 and abs(j-y)<=2 for i,j in labels)<=10)
    print("multiplicity foil, exponents and local supports passed")


if __name__=="__main__":
    flow()
    rotations()
    scheme()

"""Dyadic alignment of planar steps and perpendicular squares.

The Wilson estimates are analytic. These diagnostics are quaternion algebra,
counterexamples and exact scale checks, without any Wilson ensemble sampling.
"""
from fractions import Fraction as F
from math import sqrt, log2
from itertools import product
import numpy as np
from line_lab import su, star, norm
from check_grouped_chain import polar

rng=np.random.default_rng(802922)


def need(ok,*msg):
    if not ok:
        raise ArithmeticError(msg)


def dist(a,b):
    return np.linalg.norm(a-b,axis=(-2,-1))/sqrt(2)


def near(a,b,atol=4.e-12):
    need(np.max(abs(a-b))<=atol,np.max(abs(a-b)))


def word(data):
    # First index is along a path. Other indices may be broadcast.
    v=np.eye(2)
    for e in data:
        v=v@e
    return v


def small(shape,scale):
    x=rng.normal(size=tuple(shape)+(4,))*scale
    x[...,0]=1.
    return su(x)


def covariance():
    count=0
    for i in range(200):
        n=rng.integers(3,37)
        points=tuple(rng.integers(3,40,size=1))
        x=small((n,)+points,10**rng.uniform(-5.,-1.5))
        # A common rotation on each step can be very large.
        g=su(rng.normal(size=(n,1,4)))
        x=x@g
        a=x.mean(1)
        u=polar(a)
        spread=np.max(dist(x,u[:,None]))
        m=word(x).mean(0)
        need(norm(m-word(a))<=.5*n*(n-1)*spread**2+2.e-13)
        if norm(m)>.2:
            need(norm(polar(m)-word(u))<=n*n*spread**2+3.e-12)
        for k in (1,n//2,n-1):
            l,r=word(x[:k]),word(x[k:])
            L,R=l.mean(0),r.mean(0)
            da=max(dist(l,L))
            db=max(dist(r,R))
            near(m-L@R,((l-L)@(r-R)).mean(0))
            need(norm(m-L@R)<=da*db+1.e-13)
            if min(norm(L),norm(R),norm(m))>.5:
                need(norm(polar(m)-polar(L)@polar(R))<=4*da*db+1.e-13)
            count+=1
    # Noncommutativity makes the quadratic price sharp for a join.
    ratios=[]
    for eps in (.05,.01,.002,.0004):
        A=su(np.array([[1.,eps,0,0],[1.,-eps,0,0]]))
        B=su(np.array([[1.,0,eps,0],[1.,0,-eps,0]]))
        y=polar((A@B).mean(0))
        cost=dist(y,polar(A.mean(0))@polar(B.mean(0)))
        ratios.append(float(cost/eps**2))
        need(.99<cost/eps**2<1.01)
    # Rearranging paired labels independently changes the sign.
    need(norm(y-polar((A@B[::-1]).mean(0)))>1.99*eps**2)
    print(count,"join identities; noncommuting costs divided by squared width",ratios)


def fan(x,y):
    # A probability mean with common endpoints, reflected in its axis.
    # x,y have an auxiliary label index trailing the two spatial indices.
    n=len(x)
    mid=n//2
    out=[]
    for j in range(n):
        for t in range(1,mid+1):
            for u in range(1,mid+1):
                a=word(x[:t,0])
                b=word(y[t,:j])
                c=word(x[t:n-u,j])
                d=word(y[n-u,:j])
                e=word(x[n-u:,0])
                out.append(a@b@c@star(d)@e)
    return polar(np.mean(out,axis=0))


def lifts():
    count=0
    for n,w in product((4,6,8),(3,5,9)):
        x=small((n,n,w),.03)
        y=small((n+1,n-1,w),.04)
        z=small((n+1,n,w),.07)
        z[:,:,0]=np.eye(2)
        g=su(rng.normal(size=(n+1,n,w,4)))
        X=g[:-1]@x@star(g[1:])
        Y=g[:,:-1]@y@star(g[:,1:])
        Z=g@z@star(g[:,:,:1])
        assert_sign=np.ones(n)
        assert_sign[n//2]=-1.
        X=X*assert_sign[:,None,None,None,None]
        f=fan(x,y)
        near(fan(star(x[::-1]),y[::-1]),star(f))
        lifted=star(z[0,0])@f@z[-1,0]
        # Lift at the ends only or at every turn and run.
        q=star(z[:-1])@x@z[1:]
        r=star(z[:,:-1])@y@z[:,1:]
        near(fan(q,r),lifted)
        out=star(Z[0,0])@fan(X,Y)@Z[-1,0]
        near(out,-g[0,0,0]@lifted@star(g[-1,0,0]))
        near(polar(out.mean(0)),-g[0,0,0]@polar(lifted.mean(0))@star(g[-1,0,0]))
        # All equal-length repeated joins still reverse as a full word.
        v=small((16,w),.09)
        a=small((17,w),.04)
        def meanpath(v,a):
            return polar((star(a[0])@word(v)@a[-1]).mean(0))
        for i in range(16):
            for j in range(i+1,17):
                val=meanpath(v[i:j],a[i:j+1])
                near(star(val),meanpath(star(v[i:j][::-1]),a[i:j+1][::-1]))
                near(val,polar(word(star(a[i:j])@v[i:j]@a[i+1:j+1]).mean(0)))
                count+=1
    print(count,"lift and reversal tests, with gauge, reflection and cut changes")


def prices():
    count=0
    for j in range(1,53):
        h=(1<<j)-1
        for b in (h,h*h,(h+2)**3):
            # Dyadic joins propagated with the square root of the repetitions.
            a=sum(sqrt(h/(2**r))*(1/sqrt(b)+2**r/b) for r in range(j+1))
            need(a<8*(sqrt(h/b)+h/b))
            # Extra joins of unequal size paid once each.
            need(j*(1/sqrt(b)+h/b)<=2*j*sqrt(h/b))
            count+=1
    # Without a reversible estimate the smallest-scale mismatch may add up.
    h=10**8
    b=h**1.2
    need(h/sqrt(b)>10 and sqrt(h/b)<.2)
    # Wrong scale at either side of sqrt b for a single level.
    for s in (F(2,5),F(3,5)):
        # A short-run spread costs s-1, and projecting d=s gives s/2-1.
        # The error repeated to length b^(3/2) needs at most (s-3/2)/2.
        worst=max(s-1,-F(1,2))
        need(worst>(s-F(3,2))/2)
    print(count,"dyadic price sums and failure of linear propagation")


def powers():
    for k in range(1,301):
        eps=F(1,12*k)
        J=1
        while F(1,2**J)>=eps:
            J+=1
        L=F(3,2)-eps
        d=1-F(1,2**J)
        # Projected square, using all constituent blocks.
        need((L+max(0,L-d))/2-1<-eps/2)
        need(L/2-F(3,4)==-eps/2)
        # Accumulated loss at the balanced physical mesh.
        nt=L-F(1,2)
        need((nt-1)/2==-eps/2)
        # Apply LongFlux with a shorter pitch and a second, independent
        # discount. The two powers approach 5/2 and 9/2 separately.
        need(L+1==F(5,2)-eps)
        delta=eps/10
        need(L+(1-delta)*(3-F(1,2**(J+1)))>F(9,2)-2*eps)
        for j in range(1,J+1):
            p=1-F(1,2**(j-1))
            r=1-F(1,2**j)
            need(2*r==1+p)
            need(2*((1-F(1,2**(j+1)))-r)==r-p)
            # Gain in the strings of the preceding blocks.
            need(r/2-1<=-F(1,2))
            # Dropping the extra subdivision loses r-p in a squared bound.
            need(r-p-2 > -2)
    print("300 rational power schedules and unaveraged foil")


if __name__=="__main__":
    covariance()
    lifts()
    prices()
    powers()

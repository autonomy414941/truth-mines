"""Relative replication. python-flint for all acceptance tests.
Floating point only proposes integer center and coefficient numerators."""
from flint import arb,ctx
from math import exp,log,ceil
ctx.prec=130
A=arb
def need(x):
    if not x:raise ArithmeticError
D=A('3.99')
def jlog(d,q,r):
    u=(26*d)**r/26
    return (1+23*8*u/15)*u*(q/r)**3
def inc(d,a,b,r):
    return jlog(d,b,r).expm1().log(),r/(2*a)
def choices(d,a,b):
    return [inc(d,a,b,r) for r in (1,2,4,8) if a>=r]
def minarb(x):
    v=x[0]
    for t in x[1:]:v=v.min(t)
    return v
def lb(l,v,w,delta,i,j):
    # numerical proposals only
    z=j*.05
    if z<=delta or (z+delta)*w>=.5:return None
    left=z-delta;right=z+delta
    return [(exp(l*t),exp(-t)*(1-t*v),2**(i-1)*exp(-1/w+t),z-t) for t in (left,right)]
def attempt(lam,wl,wh,delta):
    l,v,w,dr=map(float,[lam,wl,wh,delta])
    ans=[];p=0
    for i in (1,2,3):
        def fits(t,j,data):
            h=log(2**i*t)*w
            e=t*exp(-j*.05*h)
            return all(e*(1+hz*h)>a+b*(p+t)+c*t*t for a,b,c,hz in data)
        best=float(D);bj=None
        for j in range(10,81):
            data=lb(l,v,w,dr,i,j)
            if not data or not fits(best,j,data):continue
            lo,hi=1.,best
            for it in range(14):
                mid=(lo+hi)/2
                if fits(mid,j,data):hi=mid
                else:lo=mid
            best,bj=hi,j
        if bj is None or best>=float(D)-.00020:return None
        n=ceil(100000*best)+2
        ans.append((n,bj));p+=n/100000
    return ans
def verify(l,wl,wh,delta,ans):
    p=A(0)
    for i,(n,j) in enumerate(ans,1):
        t=A(n)/100000;z=A(j)/20
        if not (1<=t and t<=D):return False
        h=(2**i*t).log()*wh
        e=t*(-h*z).exp()
        for x in (z-delta,z+delta):
            if not (x>0 and x*wh<A(1)/2):return False
            lhs=e*(1+(z-x)*h)
            rhs=(l*x).exp()+(-x).exp()*(1-wl*x)*(p+t)+2**(i-1)*t*t*(x-1/wh).exp()
            if not lhs>rhs:return False
        p+=t
    return len(ans)==3
def cell(d,a,b,wl,wh,cap):
    # l bounds lambda minus 1 from above. With min over all choices.
    levels=choices(d,a,b)
    if any(v+A(35)/4*p<0 for v,p in levels):
        if any(v*wl+p<0 for v,p in levels):return 1,0
    else:return 0,0
    ls=[(p+(v*wh).max(v*wl))/(1-p) for v,p in levels]
    l=minarb(ls)
    delta=cap/2 if wl.is_zero() else (cap/2).min(1/(56*a*wl))
    ans=attempt(l,wl,wh,delta)
    if ans and verify(l,wl,wh,delta,ans):return 1,ans[-1][0]
    return 0,0

def run(a0,b0,d0,cap0):
    a0,b0,d,cap=map(A,[a0,b0,d0,cap0])
    stack=[(a0,b0,A(0),A(4)/35,0)]
    ok=mx=0
    while stack:
        a,b,v,w,k=stack.pop()
        flag,num=cell(d,a,b,v,w,cap)
        if flag:ok+=1;mx=max(mx,num);continue
        if k==28:
            print('failed',*[float(x) for x in (a,b,v,w)])
            raise ArithmeticError
        if k%2==0:
            m=(a+b)/2;stack.extend([(a,m,v,w,k+1),(m,b,v,w,k+1)])
        else:
            m=(v+w)/2;stack.extend([(a,b,v,m,k+1),(a,b,m,w,k+1)])
    print('domain',*[float(x) for x in (a0,b0,d,cap)],'leaves',ok,'max numerator',mx,flush=True)

def single(q0,maxM):
    # k=1. Q in [q0,2q0] and M>=5/2. By convexity in M test the endpoints.
    Q=A(q0);c=A(maxM);d=A('.01981')
    for j in range(64):
        a=Q*(64+j)/64;b=Q*(65+j)/64
        J=jlog(d,b,1)
        lo=D*((-(8*D).log()/(28*a)).exp()-4*D*(-(28*a-1)*5/2).exp())
        for z in (A(5)/2,c):
            hi=((z+J/14)/(2*a-1)).exp()+3*D*(-z).exp()
            need(lo>hi)
    print('one step passed',q0,maxM)
if __name__=='__main__':
    need(8*D<32*(1-(-A(35)/4).exp()))
    for q0,maxM in [('3.6','8.073'),(3,'6.415'),('2.8','5.956')]:
        single(q0,maxM)
    # These intervals also cover all gaps between the displayed starting shapes.
    run('2.75',4,'.01981','2.5')
    run(4,8,'.01981','2.5')
    run(2,4,'.014','1.8')
    D=A('5.11')
    need(8*D<41*(1-(-A(35)/4).exp()))
    run(2,4,'.01981','1.8')

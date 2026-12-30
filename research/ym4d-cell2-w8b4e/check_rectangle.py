"""Checks for a periodic rectangle tail input, independent of a Monte Carlo.
Uses exact polynomials for coherent derivatives and k-th roots of charge
budgets. The schedule scan is numerical and includes extreme length ratios.
"""
from fractions import Fraction as Q
from math import comb,exp,log,ceil,isqrt,sqrt,factorial
from random import Random

def require(x,*message):
    if not x:
        raise ArithmeticError(message)

def mult(p,q):
    t=[Q(0) for _ in range(len(p)+len(q)-1)]
    for k,a in enumerate(p):
        for j,b in enumerate(q):
            t[j+k]+=a*b
    return t

def translated(p,x):
    return [sum(a*x**(n-j)*comb(n,j) for n,a in enumerate(p) if n>=j)
            for j in range(len(p))]

def functional(p,q,x,y,b):
    total=Q(0)
    # After applying d_x^i d_y^j to exp(bxy) and dividing by b^(i+j) exp(bxy).
    for i,u in enumerate(p):
        for j,v in enumerate(q):
            for k in range(min(i,j)+1):
                total+=u*v*comb(i,k)*comb(j,k)*factorial(k)*x**(j-k)*y**(i-k)/b**k
    return total

def recenter(p,x,y,m,a):
    one=[Q(1)]
    px,py=(translated(p,t) for t in (x,y))
    delta=py[0]-px[0]
    F=py.copy()
    F[0]=delta
    G=py.copy()
    G[0]=0
    lhs=[0]*(m*(len(p)-1)+1)
    rhs=lhs.copy()
    f,g=one,one
    for i in range(m+1):
        cost=a**i/factorial(i)
        dec=sum((a*delta)**j/factorial(j) for j in range(m-i+1))
        for j in range(len(f)):
            lhs[j]+=cost*f[j]
            rhs[j]+=cost*dec*g[j]
        f=mult(f,F)
        g=mult(g,G)
    require(lhs==rhs)

def coherent():
    rng=Random(20261230)
    def num():
        return Q(rng.randrange(-4,5),rng.randrange(1,5))
    for i in range(120):
        p=[num() for _ in range(rng.randrange(2,6))]
        q=[num() for _ in range(rng.randrange(2,6))]
        x,y,b=num(),num(),Q(rng.randrange(1,9))
        A=translated(p,y)
        B=translated(q,x)
        rhs=sum(u*v*factorial(k)/b**k for k,(u,v) in enumerate(zip(A,B)))
        require(rhs==functional(p,q,x,y,b))
        recenter(p,x,y,1+i%7,num())
    print("120 rational coherent and translated polynomial tests passed")

def check_budget(A,L,B,u,R):
    m=ceil(64*R+8*log(2*u)+64)
    lhs=log(R)+.5*(log(A)-log(B))
    require(lhs+2*L/B<=-12*log(2)-.5*log(u))
    require(lhs+2*m*L/B<=-12*log(2)-.25*log(u))
    require(2*m*L/B<=.01*log(2*u))
    require(m*log(2)>=log(8192*u))
    # e^R sum_{i>m/2} R^i/i!, by the geometric majorant at m/2
    require(R+log(2)+m/2*(1+log(2*R/m))<=-m*log(2))

def scan():
    trials=0
    for j in range(6,165):
        for n in (2**j,2**(j+1)-1):
            v=(j//2)
            w0=2**v
            require(w0<=isqrt(n)<2*w0)
            inv=0
            while v>0:
                w=2**v
                r=2**(2*v//3)
                inv+=1/(1+log(w))
                require(8*r+n/r**2<=100*n/w**(4/3))
                require(n+8*r<=2*n)
                require(1+sum(6*sqrt(2**i) for i in range(v))<=16*sqrt(w))
                for B in (2**20*n,2**35*n,2**100*n):
                    check_budget(100*n/w**(4/3),2*n,B,w,
                                 2**-24*sqrt(B/n)*(1+log(w)))
                    trials+=1
                v=2*v//3
            require(inv<5)
            for B in (2**20*n,2**35*n,2**100*n):
                for l,h in [(1,n),(n,1),(n,n),(isqrt(n),isqrt(n))]:
                    check_budget(l,l,B,h,2**-24*sqrt(B/(l*h)))
                check_budget(150,2*n,B,n,2**-24*sqrt(B/n))
                trials+=5
    # Endpoint polynomial compression dimension.
    for k in range(1,300):
        require(comb(2*k+4,4)**2<=225**k and comb(4*k+4,4)<=225**k)
    print(trials,"moment and schedule checks passed")

def cutoff():
    # On integer charges multiplication by cos(x) is a shift by +/-1.
    # The coefficient of degree 2k for a return to zero needs charge k.
    def walks(steps,c):
        u={0:1}
        for _ in range(steps):
            v={}
            for j,x in u.items():
                for t in (j-1,j+1):
                    if abs(t)<=c:
                        v[t]=v.get(t,0)+x
            u=v
        return u.get(0,0)
    for k in range(1,30):
        require(walks(2*k,2*k)==walks(2*k,k)==comb(2*k,k))
        require(walks(2*k,k-1)==comb(2*k,k)-2)
        require(walks(2*k,0)==0)
    print("29 charge cutoffs checked, vacuum truncation always fails")

if __name__=="__main__":
    coherent()
    scan()
    cutoff()
    print("RECTANGLE_CHECKS_OK")

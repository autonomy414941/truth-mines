"""Tests for rank transport by real time powers and analytic spatial slices.
No spectral values here are asserted for a physical benchmark.
"""
from fractions import Fraction as F
from itertools import combinations,permutations,product
from math import factorial, log, prod
from random import Random
import numpy as np

def need(x,*args):
    if not x:
        raise ArithmeticError(args)

rng=Random(812751)
def cycle_lengths(p):
    seen=set()
    for a in range(len(p)):
        if a in seen:
            continue
        n=0
        while a not in seen:
            seen.add(a)
            a=p[a]
            n+=1
        yield n

def exterior():
    count=0
    for N in [2,5,7,11]:
        x=[rng.randint(1,99) for _ in range(N)]
        x=sorted((F(a,sum(x)) for a in x),reverse=True)
        for r in range(1,7):
            perms=[list(cycle_lengths(p)) for p in permutations(range(r))]
            for t in [2,3,4]:
                traces={k:sum(a**(t*k) for a in x) for k in range(1,r+1)}
                hs=[prod(c)**t for c in combinations(x,r)]
                H=sum(hs,F(0))
                A=sum((-1)**(r-len(c))*prod(traces[k] for k in c)
                      for c in perms)/factorial(r)
                need(A==H and 0<=H<=1)
                H1=sum((prod(c)**(t+1) for c in combinations(x,r)),F(0))
                need(H1**t<=H**(t+1))
                if t==2:
                    top=x[r-1] if r<=N else F(0)
                    need(top**(2*r)<=H and H**2<=top**2)
                    H2=sum((prod(c)**4 for c in combinations(x,r)),F(0))
                    need(H**3<=H2)
                count+=1
    # Noninteger spectral weights invalidate the strict power test.
    f=F(1,100)
    need(f>f*f)
    print(count,"integer exterior traces including zero ranks and the power bounds")

def pressure():
    n=0
    for L in [4,6,24,70]:
        for m in [.003,.037,.13,.91,2.]:
            # Local independent chains along each coordinate line.
            def p(v):
                return sum(np.log1p(np.exp(-m*z))/z for z in v)
            p0=p([L]*4)
            p2=p([2*L]*4)
            pin=p([L//2,L,L,L])
            D=L**4*(pin-p0)/2
            delta=L**4*(p0-p2)
            need(delta<=30*D+1.e-13)
            for A in [2,3,4,7]:
                for _ in range(25):
                    v=[rng.randint(L,A*L) for i in range(4)]
                    need(L**4*(p0-p(v))<=delta*(A-1)**4*(1+1.e-12)+1.e-12)
                    v[rng.randrange(4)]=L//2
                    need(p(v)<=pin+1.e-14)
                    n+=1
    # Real nonnegative log convexity alone allows an isolated zero
    # in a spectator. The constant trace would have a fractional mass.
    for s in [F(1),F(3,2),F(2),F(3)]:
        f=((s-2)/(s+1))**2
        if s!=2:
            need(0<f<1 and f>f**2)
    print(n,"pressure box checks, and an isolated zero without integer powers")

def chart(L,A):
    # DCT with N Gauss-Chebyshev nodes. Use a mildly growing N.
    eta=1+1/(2*A)
    N=max(3,int(log(L)/log(eta)))
    th=np.pi*(.5+np.arange(N))/N
    x=1+(A-1)*(.5+.5*np.cos(th))
    D=2*np.cos(np.outer(np.arange(N),th))/N
    D[0]/=2
    # This slice can be curved in all variables. No joint complex
    # bound is required from the test function.
    E=np.array([.09,.7,2.3,4.5])
    def f(x,y,z):
        return sum(np.exp(-k*x*y*z) for k in E)/4.
    corners=[]
    for b in [0,1]:
        nodes=(np.floor(x*L)+b)/L
        frac=L*x-np.floor(x*L)
        corners.append((nodes,frac if b else 1-frac))
    G=np.zeros((N,N,N))
    for (v,c),(w,d),(u,e) in product(corners,repeat=3):
        G+=f(v[:,None,None],w[None,:,None],u[None,None,:])*(
                c[:,None,None]*d[None,:,None]*e[None,None,:])
    C=np.einsum('ai,bj,ck,ijk->abc',D,D,D,G,optimize=True)
    h=np.arange(N)
    degree=np.maximum(np.maximum(h[:,None,None],h[None,:,None]),h[None,None,:])
    need(np.max(abs(C)*eta**degree)<8)
    # A common polydisk neighborhood for all segments of the box.
    r=eta**(1/6)
    uniform=(np.abs(C)*r**(h[:,None,None]+h[None,:,None]+h[None,None,:])).sum()
    err=0.
    for _ in range(15):
        a=np.array([rng.uniform(1,A) for j in range(3)])
        b=np.array([rng.uniform(1,A) for j in range(3)])
        y=rng.random()
        v=a+y*(b-a)
        p=np.polynomial.chebyshev.chebval3d(*(2*(v-1)/(A-1)-1),C)
        err=max(err,abs(p-f(*(np.round(v*L)/L))))
        d=y+(r+1/r-2)*.1*np.exp(1j*2*np.pi*rng.random())
        w=a+d*(b-a)
        q=np.polynomial.chebyshev.chebval3d(*(2*(w-1)/(A-1)-1),C)
        need(abs(q)<=uniform+1.e-10)
    need(err<10/L)
    return N,uniform,err

def approximants():
    for A in [2,3]:
        vals=[]
        for L in [64,1000,10000,100000]:
            N,B,err=chart(L,A)
            vals.append((N,round(B,5),round(L*err,5)))
        print("separate to simultaneous bounds, A =",A,"(degree count, uniform bound, L error)",vals)

def steps():
    n=0
    for m in [1,2,4,8,16,64,100,4096]:
        for L in [2*m,2*m+2,4*m,2*(12345*m+1)]:
            t=[L+L*j//m for j in range(m+1)]
            need(t[-1]==2*L)
            for j in range(1,m+1):
                need(4*m*t[j]>=(4*m+1)*t[j-1])
        # Follow the small Taylor coefficients without exponentiating
        # the very large log bounds.
        B0=2*m*log(8*np.e)
        Bprev=B0
        for j in range(1,m+1):
            g=j/(8*m)
            Bnew=Bprev+log(g)
            need(Bnew>=B0/2-1.e-10)
            need(Bprev+log(j+j/(4*m))<=B0+log(2))
            for ell in {0,j//2,j}:
                residual=j-ell+2*g-g*(j+1-ell)
                need(residual>=g-1.e-12)
                n+=1
            Bprev=Bnew
    # Coefficient l1 norms for Lagrange bases on the unit interval.
    for j in range(1,16):
        pts=[F(r,j) for r in range(j+1)]
        total=sum(prod((1+q)/abs(p-q) for q in pts if q!=p) for p in pts)
        need(total<=F(4*j)**j/factorial(j))
    print(n,"power gains at rounded times, logarithmic iteration and interpolation costs")

if __name__=='__main__':
    exterior()
    pressure()
    approximants()
    steps()

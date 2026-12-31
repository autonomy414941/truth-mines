"""Exact checks and counterexamples for local_vacuum.md."""
from itertools import product, combinations
from fractions import Fraction as F

def heat_price():
    # P=r I+(1-r) vv^t/|v|^2 on m+1 states, v=(m,1,...,1).
    # Event: both endpoints of the half-slab equal zero.
    n=8
    for m in (16,64,256,1024,2**20):
        prob = F(m,m+1)
        rho = F(m*n-1,m*n)**n
        k = rho+(1-rho)*prob
        vac = k*prob
        tr = 1 + m*rho**2
        thermal = k*k/tr
        assert vac**2 <= k*k == tr*thermal
        assert vac > F(4,5) and thermal < F(2,m)
        assert vac**2 > F(4,5)*tr*thermal
        assert rho < 1 and tr <= 1+m*rho

def slab_examples():
    # Directional nonselfadjoint two-state path weights on a half-slab.
    for a,b in ((1,1),(3,4),(5,2)):
        v=(a,b)
        norm=a*a+b*b
        pi=[[F(x*y,norm) for y in v] for x in v]
        for r in (F(1,10),F(1,2),F(99,100)):
            for n in (1,2,5):
                p=[[r**n*int(i==j)+(1-r**n)*pi[i][j] for j in range(2)] for i in range(2)]
                for z in product((0,F(1,3),1),repeat=4):
                    k=[[p[i][j]*z[2*i+j] for j in range(2)] for i in range(2)]
                    pairs=list(product(range(2),repeat=2))
                    vac=sum(k[i][j]*pi[j][i] for i,j in pairs)
                    tr=1+r**(2*n)
                    th=sum(k[i][j]*p[j][i] for i,j in pairs)/tr
                    hs=sum(k[i][j]**2 for i,j in pairs)
                    assert vac**2<=hs<=tr*th
                    # Connected pair at positive intervening time n.
                    def amp(w):
                        return sum(w[i]*k[i][j]*v[j] for i,j in pairs)/norm
                    u=(-b,a)
                    right=amp(u)
                    left=sum(v[i]*k[i][j]*u[j] for i,j in pairs)/norm
                    cov=left*right*r**n
                    assert abs(cov)<=r**n and abs(cov)<=min(abs(left),abs(right))
    # A coin has variance one. Independent coins read on disjoint slabs
    # cannot by themselves produce any positive connected covariance.
    assert sum(a*b for a,b in product((-1,1),repeat=2)) == 0

def periodic_gaussian():
    # White metric H=I, Fourier evaluation exact for q=4,6.
    for h in ((0,2,4,2),(0,1,3,4,3,1)):
        q=len(h)
        cov=[]
        for j in range(1+q//2):
            v=F()
            for a,b,c,d in product(range(q), repeat=4):
                t=h[a]+h[b]+h[c]+h[d]
                if t:
                    v+=F(h[a]+h[b],t)*(1-F(h[(j*d)%q],2))
            cov.append(v/q**4)
        assert cov[0]==F(q**4-1,2*q**4)
        assert all(x>0 for x in cov)
        for x in cov[1:]:
            for ratio in (F(1,2),F(1),F(2)):
                # Two colors: determinant exponent -1. For general s>0
                # the same estimate follows by the tangent inequality.
                a=1+ratio*cov[0]
                variance=1/(a*a-(ratio*x)**2)-1/(a*a)
                assert variance >= (ratio*x)**2/a**4>0
        print("period",q,"temporal curvature covariances",*[str(x) for x in cov])

def recut():
    for n in (2,3,4):
        l=2*n
        def near(x,i):
            return x[i]%n==n-1
        hits=sum(near(x,i) or near(x,j)
                 for x in product(range(l),repeat=4) for i,j in combinations(range(4),2))
        assert hits==6*l**4*F(2*n-1,n*n)
        assert 2*hits <= 48*l**3
    for m in (3,9,81):
        b=13
        B=17
        p=48*B*b*m**3
        assert F(48*b*(p*m)**3,p**4) == F(1,B)

if __name__=="__main__":
    heat_price()
    slab_examples()
    periodic_gaussian()
    recut()
    print("OK: sharp heat loss, slab inequalities, independent noise, local Gaussian signal, recutting")

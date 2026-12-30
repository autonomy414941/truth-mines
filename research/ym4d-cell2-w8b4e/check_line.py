"""Independent arithmetic and finite combinatorial checks on the line argument."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
from collections import Counter

def require(x):
    if not x:
        raise ArithmeticError("line check failed")

def path(a,b,h,length):
    # Undirected unit edges recorded by initial point and positive axis.
    x=[0,*a]
    edges=[]
    for i,n in [(0,h),(1,b[0]-a[0]),(2,b[1]-a[1]),(0,length-h)]:
        for _ in range(abs(n)):
            x[i]-=int(n<0)
            edges.append((*x,i))
            x[i]+=int(n>0)
    require(x==[length,*b] and len(edges)==len(set(edges)))
    require(all(e[3]==0 or 0<e[0]<length for e in edges))
    return edges

def load(m,length,fixed=False,tied=False):
    ends=list(product(range(m),repeat=2))
    C=Counter()
    n=0
    for a in ends:
        for b in ([a] if tied else ends):
            for h in ([length//2] if fixed else range(1,length)):
                C.update(path(a,b,h,length))
                n+=1
    return F(max(C.values()),n),F(sum(v*v for v in C.values()),n*n)

def check_load():
    for m in (2,3,4,5,8,10):
        for l in (m,2*m-1):
            for tied in [False,True]:
                p,A=load(m,l,tied=tied)
                require(p<=F(2,m*m) and A<=F(8,m))
        peak,a=load(m,m)
        bad,b=load(m,m,True)
        # With the turn fixed at one cross-section, the overlap no longer
        # decays to zero. Its transverse part is 8 sum_j j^2(m-j)^2/m^5.
        require(b-F(1,m)==8*sum(F(j*j*(m-j)**2,m**5) for j in range(1,m)))
        require(b-F(1,m)>=F(1,4))
        require(a-F(1,m)==(b-F(1,m))/(m-1))
        print("m",m,"overlap",a,"fixed turn",b)

def check_clusters():
    # Enumerate supports for every chain length through 14. A site
    # is active if it receives a differentiated raw transfer. For each
    # connected cluster count roots and jumps bounded by 3 along the cycle.
    count=0
    for M in range(2,8):
        k=2*M
        count_by_shape=Counter()
        dependence=[{j,j+1} if j<M-1 else {j} for j in range(M)]
        dependence += [{k-1-j for j in d} for d in reversed(dependence)]
        for s in range(1,k+1):
            for S in combinations(range(k),s):
                count+=1
                marked={i for i,d in enumerate(dependence) if d.intersection(S)}
                require(len(marked)<=2*s)
                cuts=0
                for a,b in zip(S,S[1:]+(S[0]+k,),strict=True):
                    if b-a>3:
                        cuts+=1
                        require((a+2)%k not in marked)
                c=max(1,cuts)
                count_by_shape[s,c]+=1
        for (s,c),n in count_by_shape.items():
            require(n<=k**c*comb(s-1,c-1)*3**(s-c))
    print("cyclic supports",count)

def poly_checks():
    # Formal power series at fixed scalar entries. P projects, and S Q^2=1.
    def mul(a,b):
        return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(len(a))]
    n=15
    for B in [F(1,100), F(99,100),F(1,2)]:
        E=4*B*(1-B)
        H=[F(comb(2*k,k),4**k)*E**k for k in range(n)]
        require(mul(H,H)==[E**k for k in range(n)])
        P=[(B-F(1,2))*h for h in H]
        P[0]+=F(1,2)
        if B==F(99,100):
            require(0<1-sum(P)<F(1,10**20))
        if B==F(1,2):
            require(sum(P)==F(1,2))
        if B==F(1,100):
            require(0<sum(P)<F(1,10**20))
    S=[F(1)]+[F((-1)**j,j+10) for j in range(1,n)]
    Q=[F(1)]
    for k in range(1,n):
        Q.append(-sum((2*k-j)*S[j]*Q[k-j] for j in range(1,k+1))/(2*k))
    require(mul(S,mul(Q,Q))==[1]+[0]*(n-1))
    # A direct majorant at eta=delta=2^(-16), |s|<=2.
    eta=F(1,2**16)
    h=2*eta
    B=2*h+h*h
    E=4*(3*B+B*B)
    P=B+(F(3,2)+B)*2*E/(1-2*E)
    G=(1+P)**2*(1+h)-1
    J=2*G+G*G
    require(2*E<F(1,10) and 2*J<F(1,4) and (1+G)/(1-2*J)<2)
    print("spectral and scalar normalization series and majorants passed")

def thermal():
    # Scalar Cauchy cost. Equality for a fully visible pair with a neutral
    # spectator. The occupation lower bound V/2 is optimal in this test.
    # Probabilities 3/4,1/8,1/8. f swaps the last two, killing the spectator.
    p=[F(3,4),F(1,8),F(1,8)]
    V=p[1]+p[2]
    require(p[2]==V/2==F(1,8))
    # Conversely, one exact odd ground level need not have visible weight.
    for n in [32,1000]:
        require(F(1,n+1)<F(1,20))
    # A two-point counterexample to conditioning on just opposite halves.
    # The difference squared of f(x)=x at x=1,y=-1 exceeds its sole
    # derivative contribution 1/b for b=1, even though B=1 is positive.
    require((1-(-1))**2>1)
    # Check the binomial factors in the derivative terms of the
    # coherent kernel identity when the test function is a monomial.
    for k in range(1,13):
        for m in (1,2,3):
            # f(x)=x^m, term with k derivatives
            for x,y in [(-2,3),(1,1),(0,2)]:
                # Taylor formula for monomials versus overlap with r occurrences.
                if k<=m:
                    left=comb(m,k)**2*factorial(k)*(x*y)**(m-k)
                    right=F(factorial(m)**2*(x*y)**(m-k),factorial(k)*factorial(m-k)**2)
                    require(left==right)
    for i,j in product(range(5),repeat=2):
        # Two distinct colors or labels may be absent. A transport powers
        # estimate must include zero eigenvalues.
        for h in range(1,11):
            require(j**h>=h*i**(h-1)*j-(h-1)*i**h)
    print("thermal inequality edge cases passed")

if __name__=='__main__':
    poly_checks()
    check_clusters()
    thermal()
    check_load()
    print("BROAD_LINE_CHECKS_OK")

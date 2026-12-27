"""Check the local section-of-degree-three average by literal ideal enumeration."""
from itertools import product
from fractions import Fraction as Q
from functools import cache
from math import comb
def projective(d,p,k):
    M=p**k
    for j in range(d):
        for vec in product(*([range(0,M,p)]*j+[range(1,2)]+[range(M)]*(d-j-1))):
            yield j,vec

# General Weierstrass coefficients
def pol(w,v):
    a,b,c,d,e=w;x,y,z=v
    return y*y*z+a*x*y*z+c*y*z*z-x*x*x-b*x*x*z-d*x*z*z-e*z*z*z
def add(v,w,i,j):return tuple(i*x+j*y for x,y in zip(v,w))
def cubic(w,p,k,j,y):
    """Return coefficients of monic polynomial for the intersection or None at split 2."""
    M=p**k
    v,u=([int(a==i)-int(a==j)*y[i] for a in range(3)] for i in range(3) if i!=j)
    if pol(w,v)%p==0:
        if pol(w,u)%p:v,u=u,v
        else:
            for i in range(1,p):
                V=add(v,u,1,i)
                if pol(w,V)%p:
                    v=V;break
            else:
                assert p==2
                return None
    A,D=pol(w,v),pol(w,u)
    L=pol(w,add(v,u,1,1))
    R=pol(w,add(v,u,1,-1))
    C=(L+R)//2-A
    B=(L-R)//2-D
    return tuple((pow(A,-1,M)*a)%M for a in [D,C,B])

@cache
def lattices(p,k):
    out=[]
    for i in range(k+1):
        for j in range(k-i+1):
            if j>i or k-i-j>j:continue  # Stability under multiplication by the generator
            I,J,K=p**i,p**j,p**(k-i-j)
            for a,b,c in product(range(I),range(I),range(J)):
                def test(x,y,z,I=I,J=J,K=K,a=a,b=b,c=c):
                    w,r=divmod(z,K)
                    v,s=divmod(y-c*w,J)
                    return not (r or s or (x-a*v-b*w)%I)
                if test(0,I,0) and test(0,a,J):
                    out.append((b,c,K,test))
    return out

@cache
def count(p,k,f):
    if f==None:return comb(k+2,2)
    D,C,B=f
    return sum(test(-K*D,b-K*C,c-K*B) for b,c,K,test in lattices(p,k))

def flagged(p,k,m,d):
    """Expected # ideals of colength k, by recursion on the p-adic layers."""
    @cache
    def nests(s,n):
        if n==0:return int(s==0)
        if s<n:return 0
        return sum(nests(s-n,i)*(m*(p**(n-i)-1)//(p-1) if i<n else 1)*p**i for i in range(n+1))
    return sum(Q(nests(k-d*j,n)*(p**(d-n)-1),(p**d-1)*p**(k-d*j-n)) for j in range(k//d+1) for n in range(min(k-d*j+1,d)))

def test(w,p,K):
    m=sum(pol(w,v)%p==0 for j,v in projective(3,p,1))
    for k in range(1,K+1):
        a=0;l=0
        for j,y in projective(3,p,k):
            a+=count(p,k,cubic(w,p,k,j,y))
            l+=1
        exp=flagged(p,k,m,3)
        print('p',p,'#E',m,'k',k,l,Q(a,l),exp,flush=True)
        assert Q(a,l)==exp

if __name__=='__main__':
    test([0,0,1,-1,0],2,6)
    test([0,-1,1,-10,-20],2,5)
    test([0,0,0,-34**2,0],3,4)
    test([0,-1,1,-10,-20],3,4)
    test([0,0,0,-34**2,0],5,3)
    test([0,-1,1,-10,-20],5,3)
    test([0,0,1,-1,0],7,2)
    test([0,0,0,-34**2,0],11,2)

"""Cross-check the marked monic formula using all triangular lattices and coefficient cosets."""
from mark15 import *
def pivots(k,d,cap):
    if d==0:
        if k==0:yield ()
        return
    for i in range((k+d-1)//d,min(k,cap)+1):
        for w in pivots(k-i,d-1,i):yield (i,)+w

def inside(v,L):
    for i in reversed(range(len(L))):
        m,r=divmod(v[i],L[i][i])
        if r:return False
        for j in range(i):v[j]-=m*L[i][j]
    return True
def extend(L,V):
    if len(L)==len(V):
        yield L;return
    i=len(L)
    D=V[i-1]//V[i]
    z=(0,)+L[-1]
    for col in product(*(range(v) for v in V[:i])):
        if inside([z[j]-D*col[j] for j in range(i)],L):
            yield from extend(L+[col+(V[i],)],V)
def hnf(p,k,d):
    for row in pivots(k,d,k):
        # An ideal with last pivot divisible by p is p times a smaller one.
        # Work with the series (1-Y^d)J only.
        if row[-1]:continue
        V=[p**a for a in row]
        for L in extend([(V[0],)],V):yield L
def fast(p,d,N,M,trace):
    q=sp.Rational(1,p)
    vals=Counter()
    H=0
    for k in range(N+1):
        masks=Counter()
        for L in hnf(p,k,d):
            e=min(vcap(w[0],p,M) for w in L[:-1])
            c=vcap(L[-1][0],p,M)
            h=vcap(L[-1][-2],p,N+1)
            masks[(e,c,h)]+=1
            H+=1
        for (e,c,h),n in masks.items():
            for r in range(M+2):
                i=min(r,e)
                a=max(0,i-c)
                prob=Q(n,p**(k+a+r-i))
                for j in range(min(trace,a,h+1)+1):
                    val=prob if j<=h else -prob/(p-1)
                    vals[k,r,j]+=val
                    vals[k,r-1,j]-=val
    for j in range(trace+1):
        G=(poch(q,d)/(poch(q*X,d)*poch(Y,d-1)) if j==0 else
          (-1)**d*q**(d*j)*X**(d*(j-1))*Y**((2*j-1)*(d*(d-1)//2))*poch(X,d)/(poch(q*X,d)*poch(Y,d-1)))
        for (r,k),v in coeffs(G,N,M).items():
            assert vals[k,r,j]==v,(p,d,N,M,k,r,j,vals[k,r,j],v)
    print('p,d,N,M,j, # lattices',p,d,N,M,trace,H,'nonzero top character',[(k,r,v) for (k,r,j),v in vals.items() if v and j==trace and 0<=r<=M][:3],flush=True)
if __name__=='__main__':
    fast(2,2,7,8,4)
    fast(3,2,6,6,3)
    fast(2,3,10,5,2)
    fast(3,3,6,4,1)
    fast(2,4,7,3,1)
    fast(2,5,5,3,1)

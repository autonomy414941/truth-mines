"""Finite nonidentity certificates for O3+A6, auxiliary 4+2 profile."""
from itertools import combinations,permutations
from pathlib import Path
from runpy import run_path
V=run_path(str(Path(__file__).with_name('verify-interior-six-aux-triangle-partners.py')))
P=V['P']
inv=V['inv']

def sample(c,e,row):
    u,v,w=c
    d=[w*w-v*v,u*u-w*w,v*v-u*u]
    edge=[di*ci*ci for di,ci in zip(d,c)]
    a=[inv(di*di*ci**3) for di,ci in zip(d,c)]
    L=[(ai+(e if i==row else 0))%P for i,ai in enumerate(a)]
    k=-d[2]*inv(L[2])%P
    b=[(k*L[i]+d[i])%P for i in range(2)]
    z=[0,-d[2],d[1]]
    mean=sum(x*y for x,y in zip(L,z))*inv(sum(L))
    z=[(x-mean)%P for x in z]
    assert len(set(z))==3 and all(z)
    f=sum(edge[l]*inv(z[0]-z[j]) for j,l in ((1,2),(2,1)))
    mu=-d[0]*inv(f)%P
    assert all((sum(mu*edge[3-i-j]*inv(z[i]-z[j]) for j in range(3) if j!=i)+d[i])%P==0 for i in range(3))
    N=[(k*a[i]*z[i]*inv(2)-mu*edge[i])%P for i in range(3)]
    N += [(k*e*z[row]*inv(2))%P]+[-b[i]*z[i]*inv(2)%P for i in range(2)]
    assert sum(N[:4])%P==sum(N[4:])%P==0
    return a+[e]+b,N

def k4_five(m,n):
    o,a,b,c,p,q=m
    T=o+a+b+c
    r=p*inv(q)%P
    z=[0,1,-r,(r*b-a)*inv(c)%P]
    scale=-T*r*inv(2*(1+r)*n[4])%P
    return (sum(N*val*scale for N,val in zip(n,z))-3*inv(2)*sum(mi*val*val for mi,val in zip(m,z))+T*r)%P!=0

def run(row):
    samples=[]
    for c in ((3,1,2),(4,1,2),(5,2,3),(6,1,3),(7,2,4)):
        for e in (7,19,43,67):
            try:m,n=sample(c,e,row)
            except (ValueError,AssertionError):continue
            if all(m) and all(n):samples.append((m,n))
    for size in range(1,6):
        for I in combinations(range(6),size):
            if I in ((0,1,2,3),(4,5)):continue
            assert any(sum(n[i] for i in I)%P for _,n in samples),I
    for ix in permutations(range(4)):
        for B in ((4,5),(5,4)):
            assert any(k4_five([m[i] for i in ix+B],[n[i] for i in ix+B]) for m,n in samples), (ix,B)
    bad=[]
    for fn in ('cubic','cube_mix','path_polynomials'):
        fails=[]
        for ix in permutations(range(6)):
            def test(m,n):
                mm=[m[i] for i in ix]
                nn=[n[i] for i in ix]
                try:
                    if fn=='path_polynomials':
                        mode={(0,1,2,4,3,5):3,(0,4,3,1,2,5):4}.get(ix,0) if row==0 else 0
                        return V[fn](P,mm,nn,mode)
                    return V[fn](mm)
                except (ValueError,ZeroDivisionError,AssertionError):
                    return False
            if not any(test(m,n) for m,n in samples):fails.append(ix)
        bad.append(fails)
    print(row,len(samples),[(len(f),f[:8]) for f in bad],flush=True)
    assert not any(bad)

if __name__=='__main__':
    for row in (0,2):run(row)

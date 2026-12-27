"""LayerShift stress tests, exact rational arithmetic and local length models.
These models test the algebra. They do not instantiate the arithmetic system."""
from fractions import Fraction as F
from random import Random
from math import comb
rng=Random(418023)
I=rng.randint
def bitrank(vs):
    piv={}
    for v in vs:
        while v:
            i=v.bit_length()
            if i not in piv:
                piv[i]=v
                break
            v ^= piv[i]
    return len(piv)

# The action of (Z^j + U)^n from the U^a through U^(b-1) grade,
# reduced modulo Z^D, over F_2. There are D*(b-a) coordinates.
def cols(a,b,j,n,D):
    h=b-a
    terms=[(t,j*(n-t)) for t in range(min(h,n+1)) if comb(n,t)%2]
    for i in range(a,b):
        for r in range(D):
            yield sum(1<<((i+t-a)*D+r+s) for t,s in terms if i+t<b and r+s<D)
bad0=bad1=steps=0
for _ in range(1600):
    j,n,u=I(1,4),I(1,10),I(2,10)
    a=I(0,u-1)
    b=I(a+1,u)
    h=b-a
    d=j*max(0,n-h)
    assert not any(cols(a,b,j,n,d))
    D=j*(n+h)
    L=D*h-bitrank(cols(a,b,j,n,D))
    assert L==j*n*h
    bad0+=bool(any(cols(a,b,j,n,j*n)))
    # Project full height powers onto layers, compare lengths.
    part=sorted({0,a,b,u})
    pieces=0
    D=j*(n+u)
    for l,r in zip(part,part[1:]):
        pieces+=D*(r-l)-bitrank(cols(l,r,j,n,D))
        steps+=1
    assert pieces==D*u-bitrank(cols(0,u,j,n,D))==j*n*u
    # Picking an interval which is too short can undercount total length.
    if j*n*h-bitrank(cols(a,b,j,n,j*n))<L:
        bad1+=1
print('local tests',1600,steps,'no thickness correction',bad0,'short length',bad1)
assert min(bad0,bad1)>0

def hinge(x,k):
    return max(0,-k-x)

bad2=bad3=bad4=0
total=0
for _ in range(3600):
    p,d=F(I(2,15),3),I(1,70)
    k=F(I(0,50),4)
    drift=error=transport=left=right=defect=0
    for c in range(I(1,13)):
        t,h=F(I(1,30),11),F(I(0,10),10)
        u=t+F(I(0,3),121)
        eta=d*(u-t)+p*h*u
        change=0
        # Three atoms. The gain after deducting the exact comass is nonnegative.
        ids=[1,2,3]
        x=[F(I(-200,-10),10) for i in ids]
        v=[F(I(0,5),10) for i in ids]
        z=[t,u,u]
        m=F(I(1,12),12)
        y=[x[0]+max(0,d-p*h)*t+v[0], x[1]+d*u+v[1]]
        y.insert(1,x[2]+max(0,d-p*h)*t+v[0])
        x[1],x[2]=x[2],x[1]
        y[2]+=max(0,sum(x)+d*sum(z)-sum(y))
        for a,b,r in zip(x,y,z):
            assert a+max(0,d-p*h)*t<=b
            e=b-d*r
            assert a-eta<=e
            error+=eta*m
            drift+=(e-a)*m
            transport+=abs(e-a)*m
            left+=hinge(a,k)*m
            right+=hinge(e,k)*m
            change+=(b-a)*m
        defect+=change-m*d*(2*u+t)
        assert change>=d*(2*u+t)*m
        total+=3
    assert drift==defect>=0
    assert transport<=drift+2*error
    assert left-drift-error<=right<=left+error
    bad2+=left-drift>right
    bad3+=right>left
    bad4+=transport>drift+error
print('couplings',3600,'atoms',total,'zero error lower/upper',bad2,bad3,'factor one',bad4)
assert min(bad2,bad3,bad4)>0

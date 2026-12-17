"""Finite interval certificate for the small symmetric-dimension gap."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
import sys

from check import SCALE, natural_log_interval, choose

LN2_LO,LN2_HI=natural_log_interval(F(2))
LOGE_UP=1/LN2_LO

def log_bounds(m):
    k=m.bit_length()-1
    lo,hi=natural_log_interval(F(m,1<<k))
    lo=SCALE*(k+lo/LN2_HI)
    hi=SCALE*(k+hi/LN2_LO)
    return lo.numerator//lo.denominator, -(-hi.numerator//hi.denominator)


@lru_cache(maxsize=100000)
def log_int(m):
    a,b = log_bounds(m)
    return F(a,SCALE),F(b,SCALE)


GRID=1<<10

@lru_cache(maxsize=2048)
def grid_up(i):
    return log_int(i)[1]-10

def log_up(q):
    q=F(q)
    num,den=q.numerator,q.denominator
    k=num.bit_length()-den.bit_length()
    if (num < (den<<k)) if k>=0 else ((num<<(-k)) < den):
        k-=1
    if k>=0:
        den<<=k
    else:
        num<<=-k
    i=GRID*num//den
    # Tangent at the lower rational grid point.
    delta=F(GRID*num-i*den,i*den)
    ans=k+grid_up(i)+delta*LOGE_UP
    return min(ans,(q-1)*LOGE_UP) if q>=1 else ans


def h_up(p):
    if not (0 < p < 1):
        return F(0)
    return p*log_up(1/p)+(1-p)*log_up(1/(1-p))


def moment_caps(n):
    N=n-1
    B=[comb(N,k) for k in range(n)]
    num=[0]*n
    for k in range(n):
        a,b=0,1
        l=SCALE*(log_int(n)[1]-log_int(k+1)[0])
        l=int(l)
        for j in range(n):
            num[j]+=B[k]*b*b*l
            if j<N:
                v=(N-2*k)*b-(N-j+1)*a
                if v%(j+1):
                    raise ValueError("noninteger Krawtchouk recurrence")
                a,b=b,v//(j+1)
    p=F(n+1,2*n)
    u=(1-p)/p*log_up(1/(1-p))
    return [u+F(num[j],(1<<N)*B[j]*SCALE) for j in range(n)]


def degree_bound(lo,hi,Ij,D,n):
    v=lambda p:4*p*(1-p)
    lower=min(v(lo),v(hi))
    upper=1 if lo<=F(1,2)<=hi else max(v(lo),v(hi))
    I=max(Ij,2*D*lo,lower)
    # Geometric maximum entropy at mean at least I, divided by that mean.
    geom=log_up(1+1/I)+log_up(1+I)/I
    simple=log_int(n+1)[1]/I
    hmax=h_up(max(lower,min(F(1,2),upper)))
    r=min(F(1),upper/I)
    refined=hmax/I+r*(LOGE_UP+log_up(1/r))
    return min(geom,simple,refined)


def cover(n,j,Ij,lo,hi,rem,depth=0):
    if degree_bound(lo,hi,Ij,n-2*j,n)<=rem:
        return True
    if depth==8:
        return False
    mid=(lo+hi)/2
    return (cover(n,j,Ij,lo,mid,rem,depth+1) and
            cover(n,j,Ij,mid,hi,rem,depth+1))


def enumerate_outer(n,j, target=F(4)):
    N=1<<n
    pos=list(range(j+1))+list(range(n-j,n+1))
    if len(pos)>16:
        raise ValueError(f"unexpected large residual case: {n,j}")
    table=[[sum((-1)**t*choose(k,t)*choose(n-k,level-t)
                        for t in range(k+1))
            for k in range(n+1)] for level in pos]
    weights=[comb(n,k) for k in range(n+1)]
    Fhat=[N]+[0]*n
    previous=0
    checks=0
    for code in range(1,1<<len(pos)):
        mask=code^(code>>1)
        changed=mask^previous
        previous=mask
        jpos=changed.bit_length()-1
        sign=-2 if mask&changed else 2
        physical=sum(1<<level for i,level in enumerate(pos) if mask&(1<<i))
        if not ((physical^(physical>>1)) & ((1<<j)|(1<<(n-j-1)))):
            # The transform must still be updated for the next mask.
            for k in range(n+1):
                Fhat[k]+=sign*table[jpos][k]
            continue
        for k in range(n+1):
            Fhat[k]+=sign*table[jpos][k]
        I_num=sum(2*(n-k)*weights[k] for k in range(n)
                  if (physical^(physical>>1))&(1<<k))
        H_num=(N*N-Fhat[0]**2)*LOGE_UP
        for k,v in enumerate(Fhat[1:],1):
            if v:
                H_num+=weights[k]*v*v*(2*n-2*log_int(abs(v))[0])
        if H_num>target*N*I_num:
            raise ValueError(f"failed outer pattern: {n,j,physical}")
        checks+=1
    return checks


def main():
    fails=[]
    point = "--point-max" in sys.argv
    for n in range(13,157):
        caps=moment_caps(n)
        tail=F(0)
        for j in range((n-1)//2+1):
            bj=F(comb(n,j),1<<n)
            tail+=bj
            Ij=2*(n-j)*bj
            if Ij>=4:
                if point and 4-F(2,n) < F(391,100):
                    raise ValueError("central comparison premise")
                break
            if j<=n//16 and 8*tail<=3 and (not point or j==0 or comb(n,j)>=(1<<(4*j+1))):
                continue
            if not cover(n,j,Ij,bj,min(F(1),2*tail),4-(F(2,n) if point else 0)-caps[j]):
                fails.append((n,j))
    print(f"{len(fails)} endpoint groups need enumeration: {fails}",flush=True)
    checks=sum(enumerate_outer(n,j,4-(F(2,n) if point else 0)) for n,j in fails)
    print(f"{checks} residual outer patterns verified; all dimensions 13..156 pass")


if __name__=='__main__':
    main()

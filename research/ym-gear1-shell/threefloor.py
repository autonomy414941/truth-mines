"""Bridge A, constant-mode trial on the periodic four by four by four space.
The older single and double masks and the centered endpoint estimates
are inputs. This file certifies the additional variational estimates.
"""
from qbbridge import *
from itertools import combinations,product
from collections import Counter
from math import comb

def masks():
    d=range(3);N=192
    def mark(x,i):return 1<<(3*(16*x[0]+4*x[1]+x[2])+i)
    def nxt(x,i):return x[:i]+((x[i]+1)%4,)+x[i+1:]
    m=[mark(x,i)|mark(x,j)|mark(nxt(x,i),j)|mark(nxt(x,j),i)
       for x in product(range(4),repeat=3)for i,j in combinations(d,2)]
    below={0,*m,*(a^b for a,b in combinations(m,2))}
    assert len(below)==1+N+comb(N,2)
    # Record multiplicity by a direct mask calculation.
    seen=set();twice=set();counts=Counter()
    for a,b,c in combinations(m,3):
        h=sum(map(bool,[a&b,b&c,a&c]))
        idx=a^b^c
        assert idx not in below
        assert (a&~(b|c))and(b&~(c|a))and(c&~(a|b))
        counts[h]+=1
        if idx in seen:
            assert idx not in twice
            twice.add(idx)
            assert h in [2,3] and not a&b&c
            counts[4+h]+=2
        else:seen.add(idx)
    assert len(seen)+len(twice)==comb(N,3)
    assert counts=={0:953792,1:197376,2:8832,3:1280,6:768,7:512}
    print('triple histogram',sorted(counts.items()))
base=R('1.195')
F0=R('1.482309942')
n=192
def price():
    q0=q(base)
    g0=I(base,3)/I(base,1)
    assert 17184/(q0-R('2e-9'))**8+864/((g0-R('.0065'))*(q0-R('2e-9'))**6)<460000000
    m=R('.564')
    assert 2*q0>m
    assert n*(20*m)**2/(192+48*G+120*m*m-160*m)>115
    # Lower bound on the non-singlet pair signal even if the old tangent was small
    m=2*q0
    assert (n*(n-1)*m*m-n*G-2*1152)/2>4500
    return R(4500)*115/460000000
def estimate(a,top):
    A=q(a);g=I(a,3)/I(a,1);f3=I(a,4)/I(a,1)
    M=2*n*A
    assert 3*(M*M-n*G-3*M*M/n)>0
    den=A*A/g
    assert den>1 and A**3/f3<den**3
    B=953792+197376*den+(8832+768)*den**2+(1280+512)*den**3
    N=(M**3-R('1e-40')-3*M*(n*G+M*M/n)-3*(n*G).sqrt()*(2*n)-16*n)/6
    assert N>0 and (4*n)**3*(-base*M).exp()<R('1e-40')
    W=N*N*A**12/B
    P=price()
    assert a>=R('1.1949')
    scale=(A/q(base))**4
    V=1+scale*(F0-1+P)+W
    t,w=bound(top,V)
    print('trial pair bonus, cubic bonus, total',*[round(float(v),10) for v in (P,W,V)])
    print('theta, w', t,w)
    return w
if __name__=='__main__':
    masks()
    certify()
    assert estimate(base,R('1.19595'))<R('.02096412')<wbar
    assert estimate(R('1.19595'),R('1.196'))<R('.02097194')<wbar

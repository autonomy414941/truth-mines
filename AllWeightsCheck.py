"""Finite checks for the identities of AllWeights.md. No theorem inputs."""
from itertools import product
from math import gcd

def signed_words():
    count = 0
    for p in (5, 7, 11, 13, 17, 19, 23):
        for m in range(1, (p-1)//2):
            for f in (2,4,6,8,10):
                mod = p**f - 1
                for signs in product((-1, 1), repeat=f):
                    D = sum(s*m*p**i for i,s in enumerate(signs))
                    assert ((D*(p*p-1)) % mod == 0) == (signs == signs[2:] + signs[:2])
                    count += 1
    return count

def compare_labels():
    count=0
    for a in range(1,16):
        n = a+1
        for m in range(1,16):
            for d in (m,2*m,3*m,7*m):
                N=n*d
                for h,hc in [(-7,2),(0,0),(3,4)]:
                    w=h+hc+m
                    for j,b,i in product(range(d//m),range(m),range(n)):
                        X=j*n*m+b
                        t=X+i*m
                        k,ii=divmod(t,n)
                        assert 0 <= k < d and 0 <= ii < n
                        for e in (1,-1):
                            l1=(X if e==1 else N-1-a*m-X)-a*h
                            l2=k*n if e==1 else N-1-a-k*n
                            w1=a*h+(i if e==1 else a-i)*m+l1
                            w2=(ii if e==1 else a-ii)+l2
                            assert w1==w2==(t if e==1 else N-1-t)
                            w1c=a*hc+(a-i if e==1 else i)*m+(N-1-a*w-l1)
                            w2c=(a-ii if e==1 else ii)+(N-1-a-l2)
                            assert w1c==w2c==N-1-w1
                            count+=1
    return count

def cycles(d,s):
    seen=set()
    for i in range(d):
        if i in seen:
            continue
        cur=i
        a=[]
        while cur not in seen:
            seen.add(cur)
            a.append(cur)
            cur=(cur+s)%d
        yield a

def monomials():
    # Simulate characters whose evaluations lie even in the same cyclic
    # subgroup as the binary ratios. Work in additive exponents mod t.
    count=0
    t=10009
    for d in range(2,27):
        for n in (2,3,6,12):
            for s in range(d):
                k=d//gcd(d,s)
                blocks=list(cycles(d,s))
                assert all(len(z)==k for z in blocks)
                rows=[0]*d
                used=set()
                for block in blocks:
                    for b in range(t):
                        new={(b+k*i)%t for i in range(n)}
                        if new.isdisjoint(used):
                            used.update(new)
                            rows[block[0]]=b
                            break
                    else:
                        raise AssertionError("No choice of cycle product")
                assert len(used)==n*len(blocks)
                for block in blocks:
                    b=sum(rows[i] for i in block)%t
                    for i in block:
                        for diff in range(1,t):
                            new={(b+diff+k*j)%t for j in range(n)}
                            if new.isdisjoint(used):
                                break
                        else:
                            raise AssertionError("No way to isolate one row")
                        count+=1
    return count

def curve(a1,a2,a3,a4,a6,p):
    b2=a1*a1+4*a2
    b4=a1*a3+2*a4
    b6=a3*a3+4*a6
    b8=a1*a1*a6+4*a2*a6-a1*a3*a4+a2*a3*a3-a4*a4
    disc=-b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6
    pts=1+sum((y*y+a1*x*y+a3*y-x**3-a2*x*x-a4*x-a6)%p==0 for x,y in product(range(p),repeat=2))
    return disc,p+1-pts

if __name__=='__main__':
    assert curve(0,0,0,-1,1,5)==(-368,-2)
    assert curve(0,-1,1,-10,-20,2)==(-11**5,-2)
    assert curve(0,0,0,1,1,3)==(-496,0)
    print('Reference equations OK')
    print('Signed words',signed_words())
    print('Embeddingwise matches',compare_labels())
    print('Single-row changes',monomials())

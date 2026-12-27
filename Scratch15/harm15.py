from loc15 import *
from math import gcd
def projective(p,q):
    return [(a,1) for a in range(q)]+[(1,b) for b in range(0,q,p)]
def ramanujan(k,p,q):
    return q*(k%q==0)-q//p*(k%(q//p)==0)
def check(W,p,j):
    q=p**j
    lines=projective(p,q)
    roots=Counter(i*i%(4*q) for i in range(2*q))
    roots0=Counter(i*i%(4*q//p) for i in range(2*q//p))
    w=[roots[F(W,a,b)%(4*q)] for a,b in lines]
    M=Q(sum(w),len(w))
    if j==1:
        d=[v-M for v in w]
    else:
        d=[Q(v-roots0[F(W,a,b)%(4*q//p)]) for (a,b),v in zip(lines,w)]
    assert sum(d)==0
    D=[(l,int(v*M.denominator)) for l,v in zip(lines,d) if v]
    for (u,v),val in zip(lines,d):
        z=sum(c*ramanujan(a*v-u*b,p,q) for (a,b),c in D)
        assert z==q*val*M.denominator,(W,p,j,u,v,z,q*val*M.denominator)
    if j>1:
        for u,v in projective(p,q//p):
            assert not sum(c*ramanujan(p*(a*v-u*b),p,q) for (a,b),c in D)
    return len(lines),len(D)
def test2():
    C=0;T=0;R=0
    for W,D,P in curves():
        for p,ap,cp in P:
            if D%p==0:continue
            for j in range(1,10):
                if p**j>500:break
                t,r=check(W,p,j)
                C+=1;T+=t;R+=r
    print('Good DFT',C,T,R)
    # counterexample: mean at a bad place already changes
    W,D,P=curves()[0]
    try:check(W,11,2)
    except AssertionError: print('bad p=11 k=2, failed as expected')
    else:raise AssertionError('missing failure at bad reduction')
if __name__=='__main__':test2()

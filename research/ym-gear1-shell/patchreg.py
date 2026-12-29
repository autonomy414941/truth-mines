"""Local covariant Hodge and maximum estimates. python-flint, shell192.py."""
from shell192 import (R,ctx,sq,sc,sub,add,unit,mul,turn,inv,nxt,
                      zcheck,product,I,pairs,combinations)
from fractions import Fraction as Q
from functools import lru_cache,reduce
ctx.prec=170
def constants():
    z=Q(16,11)
    assert 16*z*z<34 and Q(30,8)*z**4<17
    assert (34+Q(256,100)*17)*Q(22,7)<256
    # hexagon constant times four, plus the commutators
    assert 8+12*Q(17321,10000)*Q(20000,19999)<30
def audit(k):
    # Small noncommuting sample. No stationarity used here.
    t=R(1)/5000
    @lru_cache(None)
    def U(x,i):
        v=tuple(t*((sum((j+2)**(a+2)*h for j,h in enumerate(x))
                    +(a+5)*(k+1)*(i+3)+x[i]*x[a])%9-4) for a in range(3))
        return unit((1,*v))
    @lru_cache(None)
    def f(x,A):
        i,j=A
        a=mul(U(x,i),U(nxt(x,i),j))
        b=mul(U(x,j),U(nxt(x,j),i))
        p=mul(a,inv(b))
        assert p[0]>R('.9999')
        return p[1:]
    def T(u,x,A,i,s):
        y=nxt(x,i,s)
        return turn(U(x,i) if s==1 else inv(U(y,i)),u(y,A))
    def D(u,x,A,i,s):
        return sub(T(u,x,A,i,s),u(x,A))
    @lru_cache(None)
    def df(x,A):
        return add(*(sc((-1)**r,D(f,x,A[:r]+A[r+1:],i,1))
                     for r,i in enumerate(A)))
    @lru_cache(None)
    def cf(x,A):
        return add(*(sc((-1)**sum(j<i for j in A),
                        D(f,x,tuple(sorted(A+(i,))),i,-1))
                     for i in I if i not in A))
    def W(x,A):
        v=[]
        for j in A:
            B=tuple(l for l in A if l!=j)
            for i in I:
                if i in A:continue
                C=tuple(sorted(B+(i,)))
                s=(-1)**(A.index(j)+C.index(i))
                r=T(lambda y,a:T(f,y,a,i,-1),x,C,j,1)
                u=T(lambda y,a:T(f,y,a,j,1),x,C,i,-1)
                v.append(sc(s,sub(r,u)))
        return add(*v)
    for x in product(range(2),repeat=4):
        top=reduce(R.max,(sq(f(tuple(a+b for a,b in zip(x,h)),A))
                for h in product(range(-1,2),repeat=4) for A in pairs))
        for A in pairs:
            L=sc(-1,add(*(D(f,x,A,i,s) for i in I for s in (-1,1))))
            dc=add(*(sc((-1)**r,D(cf,x,A[:r]+A[r+1:],i,1))
                     for r,i in enumerate(A)))
            cd=add(*(sc((-1)**sum(j<i for j in A),
                       D(df,x,tuple(sorted(A+(i,))),i,-1))
                     for i in I if i not in A))
            zcheck(sub(add(dc,cd),add(L,W(x,A))))
            assert sq(sub(L,dc)).sqrt()<R('29.99')*top
        for B in combinations(I,3):
            assert sq(df(x,B)).sqrt()<R('5.21')*top
if __name__=='__main__':
    constants()
    for k in range(7):
        audit(k)
    print(7*16*6,'plane identities and',7*16*4,'triple checks')

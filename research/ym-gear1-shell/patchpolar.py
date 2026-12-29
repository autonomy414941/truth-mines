"""Polar identities in stationary neighborhoods. python-flint, shell192/flux/robust/640."""
from shellflux import *
from shellrobust import variant
from fractions import Fraction as Fr
def square(x):return x*x
def inspect(U,region):
    u,jet,directed=calc(U,'ex')
    @lru_cache(None)
    def V(c,b,i,j):
        x=add(c,b);s=side(b,i);t=side(b,j)
        y=nxt(x,i,s);z=nxt(x,j,t);w=nxt(y,j,t)
        return sc(s*t,mul(mul(U[x,y],U[y,w]),inv(mul(U[x,z],U[z,w])))[1:])
    @lru_cache(None)
    def opp(c,b,i,j,k):
        x=add(c,b)
        return turn(U[x,nxt(x,i,side(b,i))],V(c,flip(b,i),j,k))
    def term(c,b,i,j,k):
        return sc(side(b,i),sub(opp(c,b,i,j,k),V(c,b,j,k)))
    @lru_cache(None)
    def B(c,b,i,j,k):
        return add(term(c,b,i,j,k),term(c,b,j,k,i),term(c,b,k,i,j))
    @lru_cache(None)
    def H(c,i,t):
        return sum(side(b,i)*dot(V(c,b,j,k),B(c,b,i,j,k))
                   for b in E if side(b,i)==-t for j,k in pairs if i not in (j,k))/8
    def pair(c,i,t):
        d=nxt(c,i,t)
        return sum(dot(opp(c,b,i,j,k),V(d,flip(b,i),j,k))
                  +dot(V(c,b,j,k),opp(d,flip(b,i),i,j,k))
                   for b in E if side(b,i)==-t for j,k in pairs)/16
    def check0(v):
        assert 0 in v and abs(v)<R('0.0001'),v
    a=e=f=y=b0=R(0)
    for c in region:
        x=u(c)
        T=sum(sq(B(c,h,*w)) for h in E for w in combinations(I,3))/16
        Y=jet(c)[3]
        q=Y+T/3
        assert T<R(13)*x**4
        sa=hh=jj=lk=R(0)
        for i,t in product(I,(-1,1)):
            d=nxt(c,i,t)
            g=u(d)
            h=pair(c,i,t)
            check0(h-pair(d,i,-t))
            assert h*h<=square(x*g)
            sa+=g-h/x
            hh+=H(c,i,t)
            jj+=H(d,i,-t)
            lk+=x-g
            e+=square(x.sqrt()-g.sqrt())
            assert jet(c)[1][i,t]>R('.1')*square(x)
        check0(q+hh)
        check0(lk+sa-(q-jj)/(2*x))
        a+=sa; f+=lk+sa;y+=Y/x;b0+=T/x
    print('region',len(region),'radial',e,'angular',a,'force',f,
          'Y/u',y,'B/u',b0)
def numbers():
    assert Fr(1027,1000)**2*12<13
    assert Fr(32,10)**2<Fr(32,3)<Fr(327,100)**2
    # Weighted comparison for every t>=0.
    assert 9*9+1==82
    assert 20*82*2*108==354240
    assert 20*82*2==3280
    assert 8*Fr(361,100)+Fr(327,200)+Fr(16*783,2000)<37
    assert Fr(8*9*9*361,100)+Fr(327,200)+Fr(16*783,2000)<2350
    p=Fr(999998,1000000)
    assert p-(1-p)*354240>0 and 9**(19)>8**20 and p>Fr(19,20)
    assert 354240*37+3280*13*Fr(783,1000)<13200000
if __name__=='__main__':
    numbers()
    inspect(links()[0],C1)
    inspect(variant()[0],C1)
    import shell640 as H
    g,_=H.build(H.root())
    U={(a,b):g(a,b)for x,y in H.table for a,b in [(x,y),(y,x)]}
    inspect(U,C1+[c for c in C2 if c!=C0])

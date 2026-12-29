"""Exact local test of the normal-projection identity on stationary Wilson patches.
Uses shell192, shellflux, shellrobust, shell640 and python-flint. Run with assertions."""
from shellflux import *
from shellrobust import variant
ctx.prec=220
def test(U,region):
    u,jet,old=calc(U,'ex')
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
    def facet(c,i,t):
        d=nxt(c,i,t); h=R(0);j0=R(0);raw=R(0);norm=R(0);r=R(0)
        for b in E:
            if side(b,i)!=-t:continue
            for j,k in pairs:
                x=V(c,b,j,k)
                y=V(d,flip(b,i),j,k)
                p=opp(c,b,i,j,k)
                z=sub(p,y)
                raw+=sq(z)/8
                j0+=sq(x)/8
                if i not in (j,k):
                    w=sc(-t,B(c,b,i,j,k))
                    z=sub(z,sc(R(1)/3,w))
                    h+=dot(w,x)/8
                norm+=sq(z)/8
                r+=dot(x,z)/8
        chk(j0-jet(c)[1][i,t])
        return j0,h,jet(c)[2][i],raw,norm,r
    def chk(z):
        if not (0 in z and abs(z)<R('.00001')):raise ArithmeticError(z)
    data=[]
    for c in region:
        y=jet(c)[3]
        d0=R(0);raw=R(0);z=R(0);delta=R(0);a=R(0);b=R(0)
        T=sum(sq(B(c,h,*w))for h in E for w in combinations(I,3))/16
        price=R(0)
        for i,t in product(I,(-1,1)):
            d=nxt(c,i,t)
            j,h,o,g,l,r=facet(c,i,t)
            p,k,v,f,w,s=facet(d,i,-t)
            chk((u(c)*u(c)-u(d)*u(d))-(r-s+(o-v)/2+(h-k)/3))
            chk(g-f-o+v)
            d0+=l/2;raw+=g/2;z+=3*r*r/(4*j)
            delta+=(r-s-2*(h-k)/3)/2
            a+=3*(r-s)*(r-s)/(8*(j+p))
            b+=3*j*p/(8*(j+p))*(r/j+s/p)*(r/j+s/p)
            diff=u(c).sqrt()-u(d).sqrt()
            price+=diff*diff
        chk(d0-raw+T/3)
        chk(y-d0-delta)
        if not d0-z>R('-1e-6'):raise ArithmeticError((d0,z))
        data.append((d0,z,d0-z,a,b,y,price,u(c)*u(c)))
    def row(z):
        return ' '.join('%.8g'%float(x)for x in z)
    print('N=',len(region),'T0 radial residual jump split Y e mass')
    print('C',row(data[0]))
    print('all',row(add(*data)))
if __name__=='__main__':
    test(links()[0],C1)
    test(variant()[0],C1)
    import shell640 as H
    g,_=H.build(H.root())
    U={(a,b):g(a,b)for x,y in H.table for a,b in [(x,y),(y,x)]}
    test(U,C1+[c for c in C2 if c!=C0])

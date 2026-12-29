"""Chiral normal projection. Verify local and edge identities independently using interval patches.
Run with python-flint, shell192, shellflux, shellrobust, shell640. Enable assertions."""
from shellflux import *
from shellrobust import variant
ctx.prec=200
def checkball(v):
    if not(0 in v and abs(v)<R('1e-5')):raise ArithmeticError(v)
def test(U,region):
    u,jet,_=calc(U,'ex')
    def vec(v):return tuple(v(i,j)for i,j in pairs)
    def vm(t,v):return tuple(sc(t,z)for z in v)
    def minus(a,b):return tuple(map(sub,a,b))
    def ip(x,y):return sum(dot(a,b)for a,b in zip(x,y))
    def project(s,x):
        return tuple(sc(R(1)/2,add(x[i],sc(s*a,x[5-i])))for i,a in enumerate([1,-1,1,1,-1,1]))
    @lru_cache(None)
    def V(c,b,i,j):
        x=add(c,b);s=side(b,i);t=side(b,j)
        y=nxt(x,i,s);z=nxt(x,j,t);w=nxt(y,j,t)
        return sc(s*t,mul(mul(U[x,y],U[y,w]),inv(mul(U[x,z],U[z,w])))[1:])
    @lru_cache(None)
    def tr(c,b,i):
        x=add(c,b)
        return U[x,nxt(x,i,side(b,i))]
    @lru_cache(None)
    def opp(c,b,i,j,k):
        return turn(tr(c,b,i),V(c,flip(b,i),j,k))
    def term(c,b,i,j,k):
        return sc(side(b,i),sub(opp(c,b,i,j,k),V(c,b,j,k)))
    @lru_cache(None)
    def B(c,b,i,j,k):
        if i in (j,k):return (R(0),R(0),R(0))
        return add(term(c,b,i,j,k),term(c,b,j,k,i),term(c,b,k,i,j))
    @lru_cache(None)
    def vertex(c,b,s):
        return project(s,vec(lambda j,k:V(c,b,j,k)))
    @lru_cache(None)
    def mass(c,s):
        return sum(ip(vertex(c,b,s),vertex(c,b,s))for b in E)/16
    @lru_cache(None)
    def intrinsic(c,s):
        b2=sum(sq(B(c,b,*t))for b in E for t in combinations(I,3))/16
        r=R(0)
        for b in E:
            x=vertex(c,b,s)
            for i in I:
                y=vec(lambda j,k:sub(B(c,b,i,j,k),turn(tr(c,b,i),B(c,flip(b,i),i,j,k))))
                r-=side(b,i)*ip(x,y)/16
        return r+b2/3,b2
    @lru_cache(None)
    def facet(c,i,t,s):
        d=nxt(c,i,t)
        j0=r=h=m=z=raw=R(0)
        for b in E:
            if side(b,i)!=-t:continue
            x=vertex(c,b,s);y=vertex(d,flip(b,i),s)
            P=project(s,vec(lambda j,k:opp(c,b,i,j,k)))
            w=vm(-t,project(s,vec(lambda j,k:B(c,b,i,j,k))))
            g=minus(P,y)
            l=minus(g,vm(R(1)/3,w))
            j0+=ip(x,x)/8
            r+=ip(x,l)/8
            h+=ip(x,w)/8
            m+=ip(minus(x,y),minus(g,w))/8
            z+=ip(l,l)/8
            raw+=ip(g,g)/8
        return j0,r,h,m,z,raw
    res=[]
    for c in region:
        values=[]
        for s in [1,-1]:
            a=mass(c,s);y,b2=intrinsic(c,s)
            t0=rad=jump=flux=raw=adj=R(0)
            for i,t in product(I,(-1,1)):
                d=nxt(c,i,t)
                j,r,h,m,z,g=facet(c,i,t,s)
                k,v,p,n,_,_=facet(d,i,-t,s)
                q=(jet(c)[2][i]-jet(d)[2][i])/4
                diff=a-mass(d,s)
                checkball(diff-q-(h-p)/3-(r-v))
                checkball(j+facet(c,i,-t,s)[0]-2*a)
                checkball((m-n)+(facet(c,i,t,-s)[3]-facet(d,i,-t,-s)[3]))
                t0+=z/2;raw+=g/2
                rad+=3*r*r/(4*j)
                jump+=3*(r-v)*(r-v)/(8*(j+k))
                flux+=(diff-q-h+p-m+n)/2
                adj+=(m-n)/2
            checkball(t0-raw+b2/6)
            checkball(y-t0-flux)
            if not t0-rad>R('-1e-6'):raise ArithmeticError((c,s,t0-rad))
            if c==C0 and len(region)==9 and s==-1 and a<R('.02'):
                ratio=y/(a*a.sqrt())
                curv=(y-b2/3)/(a*a.sqrt())
                if not (R('81.10532')<ratio<R('81.10534') and R('3.26598')<curv<R('3.26599')):
                    raise ArithmeticError(ratio)
                print('minority central ratios with and without B/3',ratio,curv)
            values.append((a,y,t0,rad,t0-rad,jump,flux,adj))
        checkball(sum(z[1] for z in values)-jet(c)[3])
        checkball(sum(z[0] for z in values)-u(c)*u(c))
        res.append(values)
    def row(z):return ' '.join('%.9g'%float(x)for x in z)
    print('N=',len(region),'R Y D0 radial residual jump flux correction')
    for i,s in enumerate([1,-1]):
        print('C',s,row(res[0][i]))
        print('all',s,row(add(*(v[i]for v in res))))
if __name__=='__main__':
    test(links()[0],C1)
    test(variant()[0],C1)
    import shell640 as H
    g,_=H.build(H.root())
    U={(a,b):g(a,b)for x,y in H.table for a,b in [(x,y),(y,x)]}
    test(U,C1+[c for c in C2 if c!=C0])

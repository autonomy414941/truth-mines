"""Exact intervals for the combined remainder at one center and on nine whole cubes."""
from shell192 import *
from functools import lru_cache
C0=(0,)*4
def nb(C):
    return [nxt(C,i,j)for i in I for j in (-1,1)]
C1=[C0]+nb(C0)
C2=sorted(set(C for B in C1 for C in nb(B)))
def calc(U,step=0,edge=0):
    @lru_cache(None)
    def F(x,i,j,u,v):
        if i==j:return (R(0),)*3
        a=nxt(x,i,u);b=nxt(x,j,v);c=nxt(a,j,v)
        return sc(u*v,mul(mul(U[x,a],U[a,c]),inv(mul(U[x,b],U[b,c])))[1:])
    def field(c,b,i,j):return F(add(c,b),i,j,side(b,i),side(b,j))
    @lru_cache(None)
    def jet(c):
        v=R(0);J={(i,t):R(0)for i in I for t in [-1,1]}
        O=[R(0)for _ in I]
        K=R(0);B=R(0)
        for b in E:
            x=add(c,b);sg=lambda i:side(b,i)
            a=lambda i,j:field(c,b,i,j)
            u=sum(sq(a(i,j))for i,j in pairs)
            v+=u/16
            g={}
            for i in I:
                J[i,-sg(i)]+=u/8
                K+=sq(add(*(sc(sg(i)*sg(j),a(i,j))for j in I if j!=i)))/2
                for j,k in permutations(I,2):
                    if i in (j,k):continue
                    f=turn(U[x,nxt(x,i,sg(i))],field(c,flip(b,i),j,k))
                    g[i,j,k]=sc(sg(i),sub(f,a(j,k)))
                    O[i]+=sq(g[i,j,k])/32
            B+=sum(sq(add(g[i,j,k],g[j,k,i],g[k,i,j]))for i,j,k in combinations(I,3))/16
        return v.sqrt(),J,O,8*v-K/2+sum(O)-B/3
    u=lambda c:jet(c)[0]
    # The optional slope mixes toward a positive constant. edge adds a fixed offset to u.
    r=u(C0)
    @lru_cache(None)
    def weight(c):
        if step=="P":
            M=R(0)
            for b in [c]+nb(c):
                if b in C2:
                    a=u(b)
                    if a>M:M=a
                    elif not (M>a):M=M.union(a)
            return 1/(u(c)+(M-u(c))*(R(1)/10+R(3)*u(c)/(20*M)))
        return (1-step)/(u(c)+edge)+step/r
    @lru_cache(None)
    def directed(c,i,t):
        # Stationary edge, from all 8 shared vertices. In-plane KG vanishes at both ends.
        d=nxt(c,i,t)
        a,J,O,Y=jet(c);z,Q,M,_=jet(d)
        val=z*z-a*a+(O[i]-M[i])/2
        for b in E:
            if side(b,i)!=-t:continue
            x=add(c,b)
            def G(j,k,l):
                h=side(b,j)
                f=turn(U[x,nxt(x,j,h)],field(c,flip(b,j),k,l))
                g=field(d,flip(b,i),k,l)if j==i else field(c,b,k,l)
                return sc(h,sub(f,g))
            A=R(0)
            for j,k in pairs:
                r0=G(i,j,k)
                force=sc(3,r0)
                if i not in (j,k):force=sub(force,add(r0,G(j,k,i),G(k,i,j)))
                A+=dot(field(c,b,j,k),force)
            val-=A*t/8
        return val/2
    def terms(c):
        QF=R(0);L=R(0);S=R(0);e=R(0)
        a,J,O,Y=jet(c);h=weight(c)
        for i in I:
            for t in (-1,1):
                d=nxt(c,i,t);z,Q,M,_=jet(d);f=weight(d)
                L+=(-(f-h)*(z*z-a*a+(O[i]-M[i])/2)-R(3)/4*(f-h)*(f-h)*(J[i,t]/h+Q[i,-t]/f))/2
                QF+=f*directed(c,i,t)-h*directed(d,i,-t)-R(3)/8*(f-h)*(f-h)*(J[i,t]/h-Q[i,-t]/f)
                w=z.sqrt()-a.sqrt();e+=w*w
        for b in E:
            x=add(c,b)
            Z={}
            for i in I:
                sg=side(b,i);df=weight(nxt(c,i,-sg))
                for j,k in permutations(I,2):
                    F0=field(c,b,j,k)
                    G0=field(nxt(c,i,-sg),flip(b,i),j,k)
                    H=turn(U[x,nxt(x,i,sg)],field(c,flip(b,i),j,k))
                    Z[i,j,k]=sc(sg,add(sub(H,G0),sc(R(3)*(h-df)/(2*h),F0)))
            D=sum(sq(Z[i,j,k])for i in I for j,k in pairs)
            P=sum(sq(add(*(Z[i,i,j]for i in I if i!=j)))for j in I)
            P+=sum(sq(add(Z[i,j,k],Z[j,k,i],Z[k,i,j]))for i,j,k in combinations(I,3))
            S+=h*(D-P/3)/16
        check(QF,h*Y-L-S)
        return (a*a,h*Y,L,S,e,h*Y+e-L-S)
    if step=="ex":
        return u,jet,directed
    v=[terms(c)for c in C1]
    return v,[u(c)for c in C2]
def show(z):
    return ' '.join('%.8f'%float(x)for x in [*z,z[-1]/z[0]])
if __name__=='__main__':
    a=links()
    for s in ("P",0,R(1)/2,1):
        v,q=calc(a[0],s)
        print('constant share',s)
        for z in [v[0],v[1],add(*v)]:print(show(z))
        z=add(*v)
        u=sum(t[0]*t[0].sqrt()for t in v)/z[0]
        c=4/R(6).sqrt()
        bound=2*c/((6/R(11)).sqrt()/(1+u*u/24).sqrt()+c*u/6)
        print('z and threshold',u,bound)
        assert R('3.65863')<bound<R('3.65865')
        low={'P':357373,0:382348,0.5:324724,1:254855}
        l=R(low[s if isinstance(s,str) else float(s)])/100000
        assert l<z[-1]/z[0]<l+R('0.00001')

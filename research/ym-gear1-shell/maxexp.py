"""Exact nonlinear checkerboard incoming wave. python-flint next to shellflux.py."""
from shellflux import *
ctx.prec=260
def patch(epsilon):
    r=3+2*R(2).sqrt()
    a={0:epsilon,1:r*epsilon}
    for n in range(1,4):
        a[n+1]=a[n]+((a[n]-a[n-1]).sin()+2*(2*a[n]).sin()).asin()
    for n in range(0,-3,-1):
        a[n-1]=a[n]-((a[n+1]-a[n]).sin()-2*(2*a[n]).sin()).asin()
    for n in range(-2,4):
        check((a[n+1]-a[n]).sin()-(a[n]-a[n-1]).sin()-2*(2*a[n]).sin())
    def angle(x):
        if max(x)>4 or min(x)<-3:return R(0)
        return (-1)**(x[1]%2)*a[x[0]]
    action=R(0)
    for x in product(range(-4,5),repeat=4):
        p=angle(x)
        for i in range(3):
            t=angle(nxt(x,i))-p
            assert abs(t)<R('1.e-4')
            action+=1-t.cos()
    U={}
    for x in product(range(-3,5),repeat=4):
        if dist(x)>3:continue
        for i in I:
            y=nxt(x,i)
            if dist(y)>3:continue
            t=angle(x)if i==3 else R(0)
            q=t.cos(),t.sin(),R(0),R(0)
            U[x,y]=q;U[y,x]=inv(q)
    return U,action
def direct():
    U,S=patch(R('1e-9'))
    assert 0<S<R('1.e-6')
    print('whole compact support action',S)
    a,_=calc(U)
    u,jet,d=calc(U,"ex")
    for C,row in zip(C1,a):
        e=sum((u(C).sqrt()-u(D).sqrt())*(u(C).sqrt()-u(D).sqrt())for D in nb(C))
        y=(e+row[1]-row[2]-row[3])/row[0].sqrt()
        assert R('4.34314')<y<R('4.34315')
    u,jet,d=calc(U,"ex")
    def weight(C):
        v=u(C)
        m=max([u(b)for b in [C]+nb(C)],key=float)
        assert all(m>u(b)for b in [C]+nb(C) if b!=nxt(C,0))
        return 1/(v+(m-v)*(R(1)/10+3*v/(20*m)))
    for C in C1:
        h=weight(C);s=R(0)
        for i,t in product(I,[-1,1]):
            D=nxt(C,i,t);f=weight(D)
            J=jet(C)[1][i,t];K=jet(D)[1][i,-t]
            s+=(u(C).sqrt()-u(D).sqrt())*(u(C).sqrt()-u(D).sqrt())
            s+=f*d(C,i,t)-h*d(D,i,-t)-3*(f-h)*(f-h)*(J/h-K/f)/8
        assert R('3.587')<s/u(C)<R('3.589')
    print('nine ratios enclosed')
def modes():
    for n in [1,2,3]:
        t=2+4*n
        r=1+2*n+2*R(n*(n+1)).sqrt()
        linear=R(0);quad=R(0);energy=R(0)
        T=(r-1)**2+2*n*(1+r*r)
        for j,v in [(1,r),(-1,1/r)]:
            J=((r-1)**2+4*n*r**(1+j))/T
            K=((r-1)**2+4*n*r**(1-j))/T*v*v
            B=((r-1)**2+4*n*r)/T
            delta=(v*v-1)*B
            p=(delta+3*B*(1-v))/2
            q=(-delta+3*B*v*(v-1))/2
            linear+=p/v-q
            quad-=3*(1/v-1)**2*(J-K*v)/8
            energy+=(1-v.sqrt())**2
        print(n,'scalar, linear, quadratic',energy,linear,quad)
        check(linear+R(4)*(t-1)*(t-2)/(t+2))
        check(quad-12*n*n)
        check(energy-(t+2-2*R(t+2).sqrt()))
if __name__=='__main__':
    modes()
    direct()

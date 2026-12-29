"""Common normalization, two scalar responses. All decisions use Arb, python-flint."""
from flint import arb as A,ctx
ctx.prec=125
def need(c):
    if not c:raise ArithmeticError
def check(cmax,peak,ratio):
    cmax,m,target=map(A,(cmax,peak,ratio))
    S0=(A(6)/11).sqrt()
    rho=m*m/4
    s=S0/(1+rho).sqrt()
    alpha=S0*rho
    k=2*m/3
    need(k>alpha)
    # use the cell center to choose a dual pair, then evaluate on the full cell
    def f(c,d):
        v=(1+c)/2;l=1-v
        t=v*l*d
        p=v-t;q=l-t
        ml=q-t*t/v;pl=1-3*t-ml
        return v,l,t,p,q,ml,pl
    def box(x,r,y,b):
        v,l,t,p,q,m0,p0=f(x,y)
        a=s*p.sqrt()+k*p0/p
        g=s*q.sqrt()+k*m0/q
        if a>g:one,two=1/a,1/g
        else:one=two=(p+q)/(p*a+q*g)
        # same pair is allowed
        c=x.union(x-r).union(x+r)
        d=y.union(y-b).union(y+b)
        v,l,t,p,q,m0,p0=f(c,d)
        if not (p>0 and q>0):return False
        cost=one**2*p*p.sqrt()+two**2*q*q.sqrt()
        loss=k*one**2/4-alpha*cost
        G=2*(one*p+two*q)-s*cost-k*(one**2*p0+two**2*m0)
        if not loss>0:G+=loss.union(A(0))
        J=(1-148*t/162).sqrt()
        return (1/(s+k)+3*G)/4>target*J
    count=0;maxd=0
    stack=[(cmax/2,cmax/2,A(1)/2,A(1)/2,0)]
    while stack:
        x,r,y,b,j=stack.pop()
        if box(x,r,y,b):
            count+=1
            maxd=max(maxd,j)
            continue
        if j>=35:
            raise ArithmeticError((float(x),float(y),ratio))
        if j%2==0:
            r/=2
            stack.extend([(x-r,r,y,b,j+1),(x+r,r,y,b,j+1)])
        else:
            b/=2
            stack.extend([(x,r,y-b,b,j+1),(x,r,y+b,b,j+1)])
    print('bound',float(cmax),float(m),float(target),count,maxd,flush=True)

if __name__=='__main__':
    check('.5','.3195','1.151')
    check('.25','.3195','1.19')
    check('.1','.3195','1.203')
    check('.5','.315397','1.155')
    check('.75','.3195','1.096')
    check('.5','.28','1.185')
    check('.5','.25','1.212')
    check('.5','.2','1.26')
    check('.5','.15','1.31')
    check('.5','.10','1.365')
    check('.5','.0685','1.4')

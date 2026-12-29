"""Local test on an exact polynomial infinitesimal Maxwell field. python-flint."""
from flint import fmpq_series as S, fmpq as Q,ctx
from itertools import product
from functools import lru_cache
ctx.cap=5
L=S([0,1])
I=range(3)
B=list(product((-1,1),repeat=3))
O=(0,0,0)
def step(c,i,t=1):return c[:i]+(c[i]+t,)+c[i+1:]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def diff(a,b):return tuple(x-y for x,y in zip(a,b))
def sq(a):return dot(a,a)
def calc(mu,mode=0):
    @lru_cache(None)
    def F(c,b):
        t,y,z=c
        T,Y,Z=[Q(2*x+s,2)for x,s in zip(c,b)]
        return (1+L*t+mu*L*L*(t*t/ Q(2)+Q(1,24)-(Y*Y+Z*Z)/4),
                -L*y*(1+mu*L*T)/2,-L*z*(1+mu*L*T)/2)
    @lru_cache(None)
    def norm(c):return (sum(sq(F(c,b))for b in B)/8).sqrt()
    @lru_cache(None)
    def side(c,i,t):
        data=[(F(c,b),F(c,step(b,i,-2*t)),F(step(c,i,t),step(b,i,-2*t)))for b in B if b[i]==t]
        J=sum(sq(p)for p,q,r in data)/4
        W=sum(sq(diff(p,q))for p,q,r in data)/4
        A=sum(dot(p,diff(q,r))for p,q,r in data)/4
        D=sum(sq(diff(q,r))for p,q,r in data)/4
        return J,W,A,D
    def weight(c):
        a=norm(c);v=norm(step(c,0))
        if mode==0:return 1/a
        if mode==1:return 1/(a+(v-a)*(Q(1,10)+3*a/(20*v)))
        if mode==2:return 1/(a*v).sqrt()
        if mode==3:return 2/(a+v)
        if mode==4:return 1/v
        if mode==5:return (1/a+1/v)/2
    def terms(c):
        h=weight(c);u=norm(c);e=S(0);ell=S(0);s=S(0);ph=S(0)
        for i,t in product(I,[-1,1]):
            d=step(c,i,t);v=norm(d);f=weight(d)
            J,W,A,D=side(c,i,t);K,Z,B,_=side(d,i,-t)
            delta=v*v-u*u+(W-Z)/2
            e+=(u.sqrt()-v.sqrt())**2
            ell+=(-(f-h)*delta-3*(f-h)**2*(J/h+K/f)/4)/2
            s+=(h*D+3*(h-f)*A+3*(h-f)**2*J/(2*h))/2
            ph+=(f*(delta+3*A)-h*(-delta+3*B))/2-3*(f-h)**2*(J/h-K/f)/8
        assert all((ell+s+ph)[j]==0 for j in range(5)),(e-ell-s,e+ph)
        return e-ell-s,e,ell,s
    return terms
if __name__=='__main__':
    for mu in (0,1,Q(3,2)):
        for mode,k in enumerate((0,Q(1,4),Q(1,2),Q(1,2),1,Q(1,2))):
            g=calc(mu,mode)
            for c in (O,(1,0,0),(-1,0,0),(0,1,0),(-2,3,7)):
                a,e,p,s=g(c)
                assert all(a[j]==0 for j in range(3)) and a[3]==k*(mu-Q(1,2))
                assert e[2]==Q(1,2) and e[3]==(mu-Q(1,2))*c[0]
                assert all(s[j]==0 for j in range(4))
                if mode==0:
                    assert a[4]==-Q(9,64)+Q(3,16)*mu*(1-mu)-(2*mu-3)**2*(c[1]**2+c[2]**2)*Q(1,32)
            print("mu, mode, leading cubic",mu,mode,g(O)[0][3])

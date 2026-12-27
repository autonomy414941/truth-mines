"""Unramified affine reflections for the angular root-density series."""
import mpmath as m
import functools
m.mp.dps=44
class Weyl:
    def __init__(self,p,a,q):
        self.p,self.a,self.q=m.mpf(p),m.mpf(a),m.mpf(q)
        self.t=t=m.mpf(1)/p
        self.b=b=m.sqrt(t)
        self.r=r=m.sqrt(q)
        self.lam=a*b
        self.e=m.exp(1j*m.acos(self.lam/2))
    @functools.lru_cache(maxsize=100000)
    def fac(self,x,step=1):
        return m.qp(x,self.q**step)
    def om(self,x):
        q=self.q;t=self.t
        return 1/(self.fac(t*q*x*x,2)*self.fac(t*q**3/x**2,2))
    def H(self,x):return (1-self.t*x*x)/(1-x*x)
    def J(self,x):return self.H(x)*(1-self.t*self.q*x*x)
    def mean(self,x):return 1-self.lam*x/(self.p+1)
    def M(self,x,n=0,c=1):
        H=self.H(x)
        last=1+self.b*x*c if n%2==0 else 1-self.t*x*x
        return H+(x*x)**(n//2)*(last-H)
    def ABC(self,i):
        b=self.b;q=self.q;r=self.r
        return (-b*r,-b*q,b*(q if i else r))
    def prodabc(self,i,j):
        A,B,C=self.ABC(i)
        u=self.q**j
        return (1-u)*(1-A*B*u/self.q)*(1-A*C*u/self.q)*(1-B*C*u/self.q)
    def recdiag(self,i,j):
        A,B,C=self.ABC(i)
        u=self.q**j
        return (A+B+C+A*B*C/self.q)*u-A*B*C*(1+self.q)/self.q*u**2
    @functools.lru_cache(maxsize=10000)
    def psi(self,x,i=0):
        t=self.t;q=self.q;y=q/x
        d=self.b*(self.r if i else 1)
        v=t*q/d
        out=m.mpf(1);a=0;b=1;k=1;u=1
        for j in range(3000):
            aa=self.recdiag(i,j)
            bb=self.prodabc(i,j)
            a,b=b,(self.lam-aa)*b-bb*a
            k*=v*(1-d*x*u)*(1-d*y*u)/self.prodabc(i,j+1)
            out+=k*b
            if max(abs(k*a),abs(k*b))<m.eps/100:break
            u*=q
        else:raise ValueError(q)
        return out
    def W(self,x,n=None,c=1):
        return self.om(x)*(self.H(x)*((1-self.t*self.q*x*x)/(1-self.t*self.q/x**2)*self.psi(self.q*x)-self.psi(x))+
            (self.mean(x) if n==None else self.M(x,n,c))*self.psi(x))
    def G(self,x):
        return (1-self.t*self.q/x**2)*self.W(x)
    @functools.lru_cache(maxsize=2)
    def conn(self):
        f=self.fac;b=self.b;r=self.r;q=self.q;t=self.t
        return m.re(f(b*r*self.e)*f(b*r/self.e)/(f(b*q*self.e)*f(b*q/self.e)))/(1+t*q)
    def quotient(self):
        q=self.q;t=self.t;f=self.fac
        return f(q,2)*f(t*t*q,2)/(f(q*q,2)*f(t*t*q*q,2))*self.conn()*(1+t*q)
    def err(self,x,i):
        q=self.q;t=self.t;y=q/x
        psi=lambda w:self.psi(w,i)
        return (self.J(x)*(psi(q*x)-psi(x))-self.J(y)*(psi(q*y)-psi(y)))/(x-y)-(self.lam*t+t*t*q*(x+y))*psi(x)
    def test(self):
        t=self.t;q=self.q;r=self.r;b=self.b
        zero=1/b;edge=r/b
        tol=m.mpf('1e-33')
        def chk(v,w,name):
            e=abs(v-w)/(1+abs(v)+abs(w))
            if e>tol: raise AssertionError((name,self.p,self.a,q,v,w,e))
        chk(self.psi(1/(b*r)),self.conn(),'connection')
        chk(self.G(edge)/self.om(zero),self.quotient(),'edge')
        for x in [m.mpf('.741'),m.mpf('1.119'),m.mpc('.875','.52')]:
            y=q/x
            for i in (0,1):chk(self.err(x,i),0,'difference')
            chk(self.psi(x),self.conn()*self.psi(x,1),'ratio')
            chk(self.G(x),self.G(y),'avg')
            for n,c in [(0,1),(0,-1),(1,0),(2,-1),(4,1),(7,0),(14,-1)]:
                chk(self.W(x,n,c)*self.M(1/x,n,c),self.W(1/x,n,c)*self.M(x,n,c),'B')
                chk(self.W(zero,n,c),self.M(zero,n,c)*self.om(zero),'square')
                chk((self.W(x,n,c)-self.W(x))/self.om(x)/self.psi(x),self.M(x,n,c)-self.mean(x),'wavelet')
        return self.quotient()
if __name__=='__main__':
    for p,a in [(2,1),(2,-2),(3,0),(5,-4),(7,2),(11,-5),(389,21)]:
        for q in map(m.mpf,['.12','.51','.83']):
            print(p,a,q,m.nstr(Weyl(p,a,q).test(),12),flush=True)

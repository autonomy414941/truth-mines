from weyl15 import *
class Ram(Weyl):
    def __init__(self,p,q):super().__init__(p,0,q);self.lam=-2
    def ABC(self,i):return (-self.t*self.q,-self.t*self.q**2,self.q if i else 1)
    def mean(self,x):
        t=self.t
        return 1+t*(3-t)/(1+t)*x*x
    def prodabc(self,i,j):
        A,B,C=self.ABC(i);Q=self.q**2
        u=Q**j
        return (1-u)*(1-A*B*u/Q)*(1-A*C*u/Q)*(1-B*C*u/Q)
    def recdiag(self,i,j):
        A,B,C=self.ABC(i);Q=self.q**2
        u=Q**j
        return (A+B+C+A*B*C/Q)*u-A*B*C*(1+Q)/Q*u**2
    @functools.lru_cache(maxsize=9999)
    def psi(self,x,i=0):
        t=self.t;q=self.q;y=q/x
        d=t*(q if i else 1)
        v=t*q/d
        assert i==0
        out=m.mpf(1);a=0;b=1;k=1;u=1
        for j in range(3000):
            aa=self.recdiag(i,j)
            bb=self.prodabc(i,j)
            a,b=b,(self.lam-aa)*b-bb*a
            k*=v*(1-d*x*x*u)*(1-d*y*y*u)/self.prodabc(i,j+1)
            out+=k*b
            if max(abs(k*a),abs(k*b))<m.eps/100:break
            u*=q*q
        else:raise ValueError(q)
        return out
    def W(self,x,n=None,c=1):
        return self.om(x)/self.b*(self.H(x)*(x*(1-self.t*self.q*x*x)/(1-self.t*self.q/x**2)*self.psi(self.q*x)-self.psi(x)/x)+
                (self.mean(x) if n==None else self.M(x,n,c))*self.psi(x)/x)
    @functools.lru_cache(maxsize=2)
    def conn(self):
        q=self.q;t=self.t
        return (self.fac(-1,2)/self.fac(-q,2))**2/(1+t*q)
    def quotient(self):
        return self.r * super().quotient()
    def err(self,x):
        q=self.q;t=self.t;y=q/x
        psi=self.psi
        return (x*self.J(x)*(psi(q*x)-psi(x))-y*self.J(y)*(psi(q*y)-psi(y)))/(x-y)-(t*t*q*(x*x+y*y)+t*(t*q*q+(t-1)*q-3))*psi(x)
    def test(self):
        t=self.t;q=self.q;r=self.r;b=self.b
        zero=1/b;edge=r/b
        tol=m.mpf('1e-31')
        def chk(v,w,name):
            e=abs(v-w)/(1+abs(v)+abs(w))
            if e>tol: raise AssertionError((name,self.p,self.a,q,v,w,e))
        chk(self.psi(1/(b*r)),self.conn(),'connection')
        chk(self.G(edge)/self.om(zero),self.quotient(),'edge')
        for x in [m.mpf('.741'),m.mpf('1.119'),m.mpc('.875','.52')]:
            y=q/x
            chk(self.err(x),0,'difference')
            chk(self.G(x),self.G(y),'avg')
            for n,c in [(1,0),(2,-1),(2,1),(4,1),(7,0),(14,-1)]:
                chk(self.W(x,n,c)*self.M(1/x,n,c),self.W(1/x,n,c)*self.M(x,n,c),'B')
                chk(self.W(zero,n,c),self.M(zero,n,c)*self.om(zero),'square')
                chk((self.W(x,n,c)-self.W(x))/self.om(x)/self.psi(x)*x*b,self.M(x,n,c)-self.mean(x),'wavelet')
        return self.conn()*(1+t*q)*r
if __name__=='__main__':
    for p in (17,89):
        for q in map(m.mpf,['.12','.51','.83','.93']):
            print(p,q,m.nstr(Ram(p,q).test(),12),flush=True)

"""Parametric matched asymptotic moments. All operations are over Q(z,l,q)
with z=sqrt(nu) in PS and z=nu in ER. Requires python-flint and SymPy."""
import sympy as s
from flint import fmpq_mpoly_ctx, fmpq
ctx=fmpq_mpoly_ctx.get(("z","l","q"))
one=ctx.constant(1)
def elt(a):
    if isinstance(a,int):return ctx.constant(a)
    if isinstance(a,s.Rational):return ctx.constant(fmpq(int(a.p),int(a.q)))
    return a
class R:
    def __init__(self,a,b=one):
        a,b=elt(a),elt(b)
        if not b:raise ZeroDivisionError()
        if not a:self.a=ctx.constant(0);self.b=one;return
        if not b.is_one():
            g=a.gcd(b)
            if not g.is_one(): a,b=a//g,b//g
            c=b.leading_coefficient()
            if c!=1:a,b=a/c,b/c
        self.a,self.b=a,b
    def __add__(self,c):
        if isinstance(c,S):return NotImplemented
        if isinstance(c,R):return R(self.a*c.b+self.b*c.a,self.b*c.b)
        return R(self.a+elt(c)*self.b,self.b)
    __radd__=__add__
    def __neg__(self):return R(-self.a,self.b)
    def __sub__(self,c):return self+(-c)
    def __rsub__(self,c):return -self+c
    def __mul__(self,c):
        if isinstance(c,S):return NotImplemented
        if isinstance(c,R):return R(self.a*c.a,self.b*c.b)
        return R(self.a*elt(c),self.b)
    __rmul__=__mul__
    def __truediv__(self,c):
        if isinstance(c,S):return NotImplemented
        if isinstance(c,R):return R(self.a*c.b,self.b*c.a)
        return R(self.a,self.b*elt(c))
    def __rtruediv__(self,c):return R(elt(c)*self.b,self.a)
    def __pow__(self,k):
        if k<0:return R(self.b**(-k),self.a**(-k))
        return R(self.a**k,self.b**k)
    def diff(self,q):return R(self.a.derivative(2)*self.b-self.b.derivative(2)*self.a,self.b**2)
    def coeff(self,k):
        assert self.b.degrees()[2]==0
        return R(ctx.from_dict({(i,j,0):c for (i,j,m),c in self.a.terms() if m==k}),self.b)
    def degree(self):
        assert self.b.degrees()[2]==0, self
        return self.a.degrees()[2]
    def __bool__(self):return bool(self.a)
    def __repr__(self):return "("+str(self.a)+")/("+str(self.b)+")"
    def short(self):
        d,e=self.a.factor(),self.b.factor()
        return str(d[0]/e[0])+" * "+" * ".join("("+str(f)+")^"+str(k) for f,k in d[1])+" / "+" / ".join("("+str(f)+")^"+str(k) for f,k in e[1])
z,l,q=map(R,ctx.gens())
def r(a):return a if isinstance(a,R) else R(a)
zero=R(0)
def F(a):return a
class S:
    order=3
    def __init__(self,*entries):
        self.c=list(map(r,entries))
        self.c.extend([zero]*(S.order+1-len(entries)))
        self.c=self.c[:S.order+1]
    def __getitem__(self,k):return self.c[k]
    def cut(self,k):return S(*self.c[k:])
    def __neg__(self):return S(*[-a for a in self.c])
    def __add__(self,b):
        if not isinstance(b,S):b=S(b)
        return S(*[a+z for a,z in zip(self.c,b.c)])
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        if not isinstance(b,S):b=S(b)
        return S(*[sum(self[j]*b[k-j] for j in range(k+1)) for k in range(S.order+1)])
    __rmul__=__mul__
    __radd__=__add__
    def inv(self):
        c=[1/self[0]]
        for k in range(1,S.order+1):
            c.append(-sum(self[j+1]*c[k-1-j] for j in range(k))/self[0])
        return S(*c)
    def __truediv__(self,b):return self*b.inv() if isinstance(b,S) else self*(1/r(b))
    def __rtruediv__(self,b):return self.inv()*b
    def __pow__(self,n):
        assert int(n)==n
        if n<0:return self.inv()**(-n)
        return self*self**(n-1) if n else S(1)
    def __repr__(self):return str([F(x) for x in self.c])
    def norm(self):return S(*[F(z) for z in self.c])
    # L_i(t * self)/t.
    def L(self,i):return S(*[F(-(k+1)*a+(i-q)*a.diff(q)) for k,a in enumerate(self.c)])

def er(a,b):
    n=z
    t=S(0,1)
    l=2*n/(1+n**2)
    L=2*(1-l)/(1-n)
    period2=(1-l)/(1-n)**2
    u=L*q*a
    v=L*(1-q)*b
    X=1-l+l*t*u
    Y=1-l-l*t*v
    G=(2-t*u)*u*(1-n+n*t*u)
    H=(2+t*v)*v*(1-n-n*t*v)
    A=X/((u+v)**2*G)
    B=X/((u+v)**2*H)
    R=period2*G/(u+v)**2/q
    T=period2*X*H/(Y*(u+v)**2*(1-q))-t**3*period2*l*(l-n)*(1+l)/(1-l)*v**2/(X*Y*(1-q))
    W=l*(u+v)/X
    betas=[S(0),-v/(X*(1-q))]
    return u,v,A,B,R,T,S(0),W,betas,period2*l*(l-n)*(1+l)/(1-l)

def components(metric,a,b):
    u,v,A,B,R,T,H,W,bs,power=metric(a,b)
    u1,u2=u.L(1),u.L(0)
    v1,v2=v.L(1),v.L(0)
    C=4*(A*u1**2+B*v1**2)-R/q
    D=4*(A*u2**2+B*v2**2)-T/(1-q)
    E=4*(A*u1*u2+B*v1*v2)
    return [R,T,C,D,E,H],W,bs,power


def ps(a,b):
    n=z**2
    # x=-1+t*u, y=-1-t*v
    t=S(0,1)
    L=4*(1+n-l)/(1-n)
    u=L*q*a; v=L*(1-q)*b
    x=-1+t*u; y=-1-t*v
    d=(1-n)**2
    def H(x,y):return (1+l**2-n**2+2*l*n*(1-x**2)*y+2*l*x*(1-y**2*n**2)
                      +x**2*y**2*n*(1-l**2-n**2)).norm()
    P=H(x,y); Q0=H(y,x);f=(Q0/P).norm()
    W=(1-f).cut(1)
    Gx=(2-t*u)*u*(1+l*x+n*x**2)
    Gy=-(2+t*v)*v*(1+l*y+n*y**2)
    A=(2*P/((u+v)**2*d*Gx)).norm()
    B=(-2*P/((u+v)**2*d*Gy)).norm()
    def Z(x,y,gx,gy):
        j=d-l**2
        return (2/((u+v)**2*d)*(gx*(1-y**2)*(j*(1+n)+y*l*(1-l**2+2*n-3*n**2))+
          gy*(2*l**2+x*l*(d+l**2)+x**2*j*(1+n)+x**3*l*(1-l**2-3*n**2+2*n**3)
          -x**4*(1-n)*n*(-1+l**2+n**2)))).norm()
    c=-2*l*1
    o1=(c*(2-t*u)*u*y*z/Q0/q).norm()
    o2=(-c*v/(1-l+n)*(1+l-n+x*x*y*n*(1-l-n)+2*n*x*(1-y))/Q0/(1-q)).norm()
    bs=[(-f*o1).norm(),(-f*o2).norm()]
    R=(Z(y,x,Gy,Gx)/Q0/q-f*t**3*o1**2*q).norm()
    T=(-Z(x,y,Gx,Gy)/Q0/(1-q)-f*t**3*o2**2*(1-q)).norm()
    C=(2*(2-t*u)*u*(2+t*v)*v*l*z*(1+l**2-n**2+2*(x+y)*l*n
       -x*y*n*(1-l**2-n**2))/((u+v)*d*Q0*q*(1-q))).norm()
    return u,v,A,B,R,T,(t**2*C-t**3*f*o1*o2).norm(),W,bs,(1+n)**2-l**2

def flatvariation(k):
    x=s.Symbol('x')
    p=s.symbols(f"a:{2*k+2}")
    a=sum(u*x**j for j,u in enumerate(p[:k+1]))
    b=sum(u*x**j for j,u in enumerate(p[k+1:]))
    w=x*a+(1-x)*b
    A=a-2*w; B=b-2*w
    op=lambda i,y:-k*y+(i-x)*y.diff(x)
    L=[A,B,2*op(1,A),2*op(0,B),op(0,A)+op(1,B)]
    tags=[(i,d) for i in range(5) for d in range(k-(i>=2),k+2)]
    eq=[L[i].expand().coeff(x,d) for i,d in tags]
    M,_=s.linear_eq_to_matrix(eq,p)
    cols=M.rref()[1]; rows=M.T.rref()[1]
    return tags,M,cols,rows,-M.extract(rows,cols).inv()

def solve(metric):
    a,b=[1],[1]
    for k in range(1,6):
        S.order=k
        h,_,_,_=components(metric,S(*a),S(*b))
        tags,M,cols,rows,I=flatvariation(k)
        assert all(w[k].degree()<=k+1 for w in h)
        v=[h[i][k].coeff(d) for i,d in tags]
        c=[zero]*(2*k+2)
        for i,j in enumerate(cols):
            c[j]=sum(v[t]*I[i,b0] for b0,t in enumerate(rows))
        assert all(not (v[i]+sum(c[j]*M[i,j] for j in cols)) for i in range(len(v)))
        a.append(sum(u*q**j for j,u in enumerate(c[:k+1])))
        b.append(sum(u*q**j for j,u in enumerate(c[k+1:])))
        print("k",k,"map",a[-1].short(),b[-1].short(),flush=True)
    h,W,bs,power=components(metric,S(*a),S(*b))
    for i,w in enumerate(h):
        assert not (w[0]-(1 if i<2 else 0))
        for k in range(1,6):
            assert w[k].degree()<=k-1-(i>=2)
    for w in [W]+bs:
        assert all(w[k].degree()<=k for k in range(5))
    print('mass',W[0].short(),flush=True)
    for ch in (1,-1):
        X,Y,C,D,E,H=h
        Z=(bs[0]-ch*bs[1])**2*power/W
        vals=[]
        for k in [2,3,4,5]:
            radial=(X-Y)[k].coeff(k-1)
            hww=radial-2*ch*H[k].coeff(k-2)
            hnn=radial+(C+D-2*E)[k].coeff(k-2)
            assert not hnn
            bww=Z[k-2].coeff(k-2)
            vals.append((hww,bww))
            print("ch",ch,"k",k,"H",hww.short(),"B",bww.short(),flush=True)
        for hh,bb in vals[1:]:
            det=vals[0][0]*bb-hh*vals[0][1]
            print('det',det.short(),flush=True)
if __name__=="__main__":
    for family in (er,ps):
        print("Family",family.__name__,flush=True)
        solve(family)

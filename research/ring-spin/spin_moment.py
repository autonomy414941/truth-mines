"""Adapt AF coordinates and isolate highest harmonic coefficients.  Work in
t = 1/r^2, q = |Y01|^2/r^2.  x=-1+L*t*q*a,y=-1-L*t*(1-q)*b.
All rational operations are on truncated series with exact coefficients.
"""
import sympy as s
from sympy import Rational as Q, factor as F
q=s.symbols("q")
zero=s.S.Zero
class S:
    order=3
    def __init__(self,*entries):
        self.c=list(map(s.sympify,entries))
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
    def __truediv__(self,b):return self*b.inv() if isinstance(b,S) else self*(1/s.sympify(b))
    def __rtruediv__(self,b):return self.inv()*b
    def __pow__(self,n):
        assert int(n)==n
        if n<0:return self.inv()**(-n)
        return self*self**(n-1) if n else S(1)
    def __repr__(self):return str([F(x) for x in self.c])
    def norm(self):return S(*[F(z) for z in self.c])
    # L_i(t * self)/t.
    def L(self,i):return S(*[F(-(k+1)*a+(i-q)*a.diff(q)) for k,a in enumerate(self.c)])

def er(a,b,n=Q(1,2)):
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
    betas=[S(0),-s.sqrt(period2*l*(l-n)*(1+l)/(1-l))*v/(X*(1-q))]
    return u,v,A,B,R,T,S(0),W,betas

def components(metric,a,b):
    u,v,A,B,R,T,H,W,bs=metric(a,b)
    u1,u2=u.L(1),u.L(0)
    v1,v2=v.L(1),v.L(0)
    C=4*(A*u1**2+B*v1**2)-R/q
    D=4*(A*u2**2+B*v2**2)-T/(1-q)
    E=4*(A*u1*u2+B*v1*v2)
    return [R,T,C,D,E,H],W,bs

def solve(metric,kmax=3):
    aa,bb=[1],[1]
    for k in range(1,kmax+1):
        S.order=k
        z=s.symbols(f"z:{2*k+2}")
        # Permit one more degree at each order by adjusting ansatz if indicated.
        d1,d2=map(lambda zs:sum(v*q**i for i,v in enumerate(zs)),[z[:k+1],z[k+1:]])
        a,b=S(*aa,d1),S(*bb,d2)
        hh,W,bs=components(metric,a,b)
        vals=[s.cancel(t[k]) for t in hh]
        eqs=[]
        for i,e in enumerate(vals):
            qe=s.Poly(e,q)
            for (j,),val in qe.terms():
                if j>=k-(i>=2):eqs.append(val)
        sol=s.linsolve(eqs,z)
        print("k",k,"solution",sol,flush=True)
        assert sol!=s.EmptySet
        sub=dict(zip(z,next(iter(sol))))
        extra=dict.fromkeys(z,0)
        aa.append(F(d1.subs(sub).subs(extra)))
        bb.append(F(d2.subs(sub).subs(extra)))
        print("map",aa[-1],bb[-1],flush=True)
    a,b=S(*aa),S(*bb)
    hh,W,bs=components(metric,a,b)
    print('map',a,b)
    for i,h in enumerate(hh):
        print('h',i,h)
    print('W/t',W,'beta/t',bs,flush=True)
    return a,b,hh,W,bs
def topmoment(rows):
    a,b,h,W,bs=rows
    for i,w in enumerate(h):
        assert s.cancel(w[0]-(1 if i<2 else 0))==0
        for k in range(1,S.order+1):
            assert s.degree(s.cancel(w[k]),q)<=k-1-(i>=2)
    for k in range(2):
        for j in ([W]+bs):
            assert s.degree(s.cancel(j[k]),q)<=k
    def coef(w,k,d):return s.cancel(w[k]).expand().coeff(q,d)
    ans={}
    for ch in (1,-1):
        # Null n=(1,0,i,0), transverse w=(0,1,0,ch*i).
        # For h, C+D-2E is the radial block contribution to n.h.n.
        R,T,C,D,E,H=h
        A=(bs[0]-ch*bs[1])**2/W
        slopes=[]
        MM=[]
        for k in [2,3]:
            hww=F(coef(R-T,k,k-1)-2*ch*coef(H,k,k-2))
            hnn=F(coef(R-T,k,k-1)+coef(C+D-2*E,k,k-2))
            bww=F(coef(A,k-2,k-2))
            assert hnn==0
            slopes.append(F(hww/bww) if bww!=0 else None)
            MM.append((hww,bww))
        det=F(s.Matrix(MM).det())
        print("ch",ch,"rows",MM,"ratios",slopes,"det",det,flush=True)
        ans[ch]=det
    return ans

if __name__=="__main__":
    out=topmoment(solve(er))
    assert all(out.values())

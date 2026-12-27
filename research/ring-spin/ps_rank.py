"""All-parameter PS stationary rotation-plane determinant. python-flint."""
from flint import fmpz_mpoly_ctx
ctx=fmpz_mpoly_ctx.get(["x","y","l","n"])
x,y,l,n=ctx.gens()
def G(x):
    return (1-x**2)*(1+l*x+n*x**2)
def H(x,y):
    return 1+l**2-n**2+2*l*n*(1-x**2)*y+2*l*x*(1-y**2*n**2)+x**2*y**2*n*(1-l**2-n**2)
def Z(x,y):
    q=(1-n)**2-l**2
    return G(x)*(1-y**2)*(q*(1+n)+y*l*(1-l**2+2*n-3*n**2))+G(y)*(2*l**2+x*l*((1-n)**2+l**2)+x**2*q*(1+n)+x**3*l*(1-l**2-3*n**2+2*n**3)-x**4*(1-n)*n*(-1+l**2+n**2))
J=(x-y)*(1-x**2)*(1-y**2)*l*(1+l**2-n**2+2*(x+y)*l*n-x*y*n*(1-l**2-n**2))
A=H(x,y)
B=H(y,x)
L=1-l+n
a=(1+y)*(1+l-n+x*x*y*n*(1-l-n)+2*n*x*(1-y))
b=(1-x*x)*y*L
assert -Z(x,y)*Z(y,x)-n*J**2==-(1-n)**2*A*B*G(x)*G(y)
def numerator(c,d):
    return [c.derivative(i)*d-c*d.derivative(i) for i in range(2)]
p,q=numerator(B,A)
r=numerator(a,B)
t=numerator(b,B)
def D(i,j):
    return r[i]*r[j]*Z(y,x)+n*(r[i]*t[j]+r[j]*t[i])*J-n*t[i]*t[j]*Z(x,y)
M=(p*p*G(x)+q*q*G(y))*D(0,1)-p*q*(D(0,0)*G(x)+D(1,1)*G(y))
print(len(M),M.degrees(),flush=True)
R=M/(G(x)*G(y)*B**2*L)
print(len(R),R.degrees(),flush=True)
W=M/(-4*G(x)*G(y)*B**2*L**2*A*l**2*(n-1)**4)
print("residual degree",W.degrees(),len(W))

import sympy as s
u,v=s.symbols('u v')
def at(poly,a,b):
    return s.Poly.from_dict(coeffs(poly,a,b),(u,v), domain=s.QQ)
def coeffs(poly,a,b):
    c={}
    for (i,j,k,r),m in poly.terms():
        ix=(int(i),int(j))
        c[ix]=c.get(ix,0)+int(m)*a**int(k)*b**int(r)
    return c
def inspect(a,b):
    T=at(W,a,b)
    P,Q=at(p,a,b),at(q,a,b)
    Z=at(G(x),a,b)*P*T.diff(u)-at(G(y),a,b)*Q*T.diff(v)
    assert s.gcd(T,Z).total_degree()==0
    assert s.gcd(P,Q).total_degree()==0
    print("lambda,nu",a,b,"gcd checks OK, degrees",T.total_degree(),Z.total_degree())
    if a==s.Rational(667,1000):
        roots=T.as_expr().subs(v,-s.Rational(11,5)).as_poly(u).intervals(inf=-1,sup=1,eps=s.Rational(1,10**6))
        assert len(roots)==2 and all(r[1]==1 for r in roots)
        print("simple roots at y=-11/5",roots)
    # Directly compare with the metric, at an interior point and f=0.
    import ring_metric as rm
    for X,Y in [(s.Rational(-1,3),s.Rational(-11,5) if a==s.Rational(667,1000) else s.Rational(-3,2)),
                (0,-(1+a*a-b*b)/(2*a))]:
        pt={rm.x:X,rm.y:Y}
        met=rm.g.subs({rm.l:a,rm.n:b}).applyfunc(s.factor)
        h=met[1:3,1:3]
        k=met.extract([0,3,4],[0,3,4])
        J=k[:,0].jacobian([rm.x,rm.y]).subs(pt)
        d=-J[0,:].T
        LHS=s.factor(s.Matrix.hstack(d,J.T*k.subs(pt).inv()*J*h.subs(pt).inv()*d).det())
        RHS=4*a**4*((1+b)**2-a**2)*(X-Y)**4*(1-b)**6*T.eval({u:X,v:Y})/at(A,a,b).eval({u:X,v:Y})**7
        assert s.cancel(LHS-RHS)==0
        print("metric determinant check",X,Y,s.N(LHS,8))
inspect(s.Rational(667,1000),s.Rational(1,9))
inspect(s.Rational(13,18),s.Rational(1,9))

# Exact signs for the profile, including the transition jets
from sympy import Poly, Rational as Q, Function, symbols, diff, cancel, binomial
x,y,z=symbols('x y z')
H=Function('H')(x)
v=Function('v')(x)
P=H-x*v*y**2
X,Y=P.diff(x),P.diff(y)
Z,W,N=X.diff(x),Y.diff(x),Y.diff(y)
B1=3*X**2-4*P*Z
B2=x*(3*X*Y-4*P*W)-2*P*Y
B3=x**2*(3*Y**2-4*P*N)+4*x*P*X+4*P*(1-P)
A1=x*(X**2-P*Z)-P*X
A2=x*(X*Y-P*W)-P*Y
A3=x**2*(Y**2-P*N)+x*P*X+2*P*(1-P)
R=cancel((B1*B3-B2**2)/(x**2*P))
D=cancel((A1*A3-x*A2**2-x*X**2*P)/(x**3*P))
S=cancel((2*x**3*v+x*H.diff(x)+1-H)/(x*x))
F=[R,D,A1,B1,S]
def coeff(Q):
    p=Poly(cancel(Q),y)
    assert all(i%2==0 for (i,),a in p.terms())
    return [p.nth(i) for i in range(0,p.degree()+1,2)]
C=list(map(coeff,F))
def specialize(h,w,minus=False):
    u=x if not minus else -z
    def sub(f):return cancel(f.subs({H:h,v:w}).doit().subs(x,u))
    return [list(map(sub,c)) for c in C]
k=Q(8,3)
h=(1-x)**4
w=k-Q(16,5)*x*x+Q(23,15)*x**3
cp=specialize(h,w)
assert cp[0][0]==0
for a,n in [(cp[0][1:],2),(cp[1],3),(cp[2],2),(cp[4],0)]:
    assert all(c==0 for c in a[n+1:])
    for i in range(n+1):
        p=Poly(sum(binomial(n-j,i-j)*a[j]*h**j*(x*w)**(i-j)
                   for j in range(i+1)),x,domain='QQ')
        assert all(p(Q(t,4))>0 for t in (1,2,3))
        m=p.degree()
        for t in range(4):
            b=Poly(p.as_expr().subs(x,(t+x)/4),x)
            for l in range(m+1):
                assert sum(binomial(m-j,l-j)*b.nth(j) for j in range(l+1))>=0
        print(m,end=' ')
    print()
g=1+4*z+6*z**2+k*z**3+z**3/(1+z)
cm=specialize(g.subs(z,-x),k,True)
for a in [cm[0],cm[1],cm[2],cm[3][:1],cm[4]]:
    for c in a:
        if not c: print('-',end=' ');continue
        p,q=map(lambda t:Poly(t,z,domain='QQ'),c.as_numer_denom())
        assert q(0)>0 and min(q.all_coeffs()+p.all_coeffs())>=0
        print((p.degree(),q.degree()),end=' ')
    print()
# Origin jets, with arbitrary bounded indicated parameters.
e= symbols("e")
vv,ww=symbols('vv ww');vp=vv+ww*(x-z)+e*(x-z)**2/2
a,b,c=symbols('a b c')
u,l,m=symbols('u l m')
hm=u-l*(x+z)+m*(x+z)**2/2
jm=(1+z)**4-a*z**3
sub={u:jm,l:jm.diff(z)-b*z**2,m:jm.diff(z,2)-(6*b+c)*z}
for row in specialize(h,vp):
    print([Poly(cancel(f.subs(x,z)),z).nth(0).subs({vv:k,ww:0}) for f in row])
for row in specialize(hm,k,True):
    p=[Poly(cancel(f.subs(sub)),z) for f in row]
    print([t.nth(0) for t in p],p[0].nth(1))


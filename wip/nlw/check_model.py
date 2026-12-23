# Checks (1) the wave operator in horospherical coordinates of the backward cone,
# (2) the radial (X-only) reduction of the phase equation and its fixed point / sonic value.
import sympy as sp
t,x1,x2,x3,al=sp.symbols('t x1 x2 x3 alpha',real=True)      # t = T - time > 0
tau,X,W1,W2=sp.symbols('tau X W1 W2',real=True)
V=t+x3; U=t-x3
sub={tau:-sp.log(V),X:U/V-(x1**2+x2**2)/V**2,W1:x1/V,W2:x2/V}
def model(f,a):   # (d_tau + X d_X + a) f_X + Lap_W f
    fX=sp.diff(f,X)
    return sp.diff(fX,tau)+X*sp.diff(fX,X)+a*fX+sp.diff(f,W1,2)+sp.diff(f,W2,2)
tests=[sp.exp(tau/3)*X**2*W1, sp.sin(X+2*W1)*sp.cos(tau)+W2**3*X, X**3+W1**2*X*tau, sp.exp(-X)*W2*W1*tau**2]
pt={t:sp.Rational(17,10),x1:sp.Rational(3,10),x2:-sp.Rational(1,5),x3:sp.Rational(2,5)}
print("d(V)/power: box(V^-a f) against V^(-a-2) * c * model")
for a in (sp.Rational(1,3),sp.Rational(1,4)):
    for f in tests:
        u=(V**(-a)*f.subs(sub,simultaneous=True))
        box=sum(sp.diff(u,v,2) for v in (x1,x2,x3))-sp.diff(u,t,2)
        lhs=sp.N(box.subs(pt),30); s0={k:v.subs(pt) for k,v in sub.items()}
        rhs=sp.N((V**(-a-2)).subs(pt)*model(f,1+a-1).subs(s0),30)
        rhs1=sp.N((V**(-a-2)).subs(pt)*model(f,a+1).subs(s0),30)
        print(a, sp.N(lhs/rhs,12), sp.N(lhs/rhs1,12))

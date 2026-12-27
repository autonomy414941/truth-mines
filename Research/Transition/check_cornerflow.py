"""Checks for cornerflow.tex.  Requires Python 3, SymPy and mpmath.

Curvature and differential identities are checked symbolically.
Numerical checks only stress the explicit Euler integral and estimates.
"""
import sympy as S
import mpmath as mp
from sympy import diff as D
from sympy import Rational as Q


def christoffel_and_ricci(g, coords):
    gi = g.inv()
    I = range(len(coords))
    ch = [S.Matrix(len(I), len(I), lambda i,j:S.simplify(sum(
        gi[k,l]*(D(g[l,i],coords[j])+D(g[l,j],coords[i])-D(g[i,j],coords[l]))/2
        for l in I))) for k in I]
    ric = S.Matrix(len(I),len(I),lambda i,j:S.simplify(sum(
        D(ch[k][i,j],coords[k])-D(ch[k][i,k],coords[j])
        +sum(ch[k][k,l]*ch[l][i,j]-ch[k][j,l]*ch[l][i,k] for l in I)
        for k in I)))
    return ch, ric


z,t,x,y,w,d,b = S.symbols("z t x y w d beta", positive=True)
R = z+t
A, B = (S.Function(name)(z,t) for name in ("A","B"))
G = S.Matrix([[0,-A,0,0],[-A,0,0,0],
    [0,0,R*S.exp(2*B),0],[0,0,0,R*S.exp(-2*B)]])
_,ric = christoffel_and_ricci(G, [z,t,x,y])
res = 2*R*D(B,z,t)+D(B,z)+D(B,t)
for i,k in enumerate((z,t)):
    assert S.simplify(ric[i,i]-1/(2*R**2)-D(A,k)/(A*R)+2*D(B,k)**2)==0
assert S.simplify(ric[0,1]+D(S.log(A),z,t)-1/(2*R**2)+2*D(B,t)*D(B,z))==0
for i in [2,3]:
    assert S.simplify(ric[i,i]/G[i,i]-(-1)**i*res/(R*A))==0
assert all(ric[i,j]==0 for i in range(4) for j in range(4) if i!=j and max(i,j)>1)
assert S.simplify(D(2*R*D(B,z)**2,t)+2*D(B,t)*D(B,z)-2*D(B,z)*res)==0
print("All vacuum equations and closed constraint form passed")

f = S.Function("f")
betaODE = w*(1+w)*D(f(w),w,2)+(b+Q(1,2)+(b+Q(3,2))*w)*D(f(w),w)+b*f(w)/2
test = d*t**(-b)*f(z/t)
epd = 2*R*D(test,z,t)+D(test,z)+D(test,t)
assert S.simplify((epd*t**(b+1)/(2*d)).subs(z,w*t)+betaODE)==0
# Euler integral recurrence, including the two logarithmic constraints.
n = S.symbols("n",integer=True,nonnegative=True)
ratio = -(n+b)*(n+Q(1,2))/((n+1)*(n+Q(1,2)+b))
assert S.simplify((n+1)*(n+b+Q(1,2))*ratio+n*(n-1)+(b+Q(3,2))*n+b/2)==0
beta = Q(1,12)
assert beta*6==Q(1,2) and (Q(13,14)*Q(75,76))**4*Q(22,7)**2*20<144
print("Homogeneity ODE, all-order recurrence and rigorous rate ratio >20 passed")

# Full null change of variables in both optical and angle coordinates.
A,Fu,Fy,W,Z,V = S.symbols("A Fu Fy W Z V",positive=True)
Ft = -A*Fy**2/(2*Z)
# V=-dt/dv > 0, U=-u
J = S.Matrix([[-Fu,-Ft*V,0,Fy],[0,-V,0,0],[0,0,1,0],[0,0,0,1]])
base = S.Matrix([[0,-A,0,0],[-A,0,0,0],[0,0,W,0],[0,0,0,Z]])
actual = J.T*base*J
shift=-V*A*Fy/Z
expect = S.Matrix([[0,-V*A*Fu,0,0],[-V*A*Fu,Z*shift**2,0,-Z*shift],[0,0,W,0],[0,-Z*shift,0,Z]])
assert (actual-expect).applyfunc(S.simplify)==S.zeros(4)
assert actual.inv()[0,0]==actual.inv()[1,1]==0
# Characteristic variation at a fixed initial angle.
C,Cz,p,ps,ys,zs = S.symbols("C C_z p p_s y_s z_s")
dcontact = Cz*zs*p**2+2*C*p*ps-(-Cz*p**3)*ys-p*(2*Cz*zs*p+2*C*ps)
assert S.simplify(dcontact + Cz*p**2*(zs-p*ys))==0
print("Null graph, shift, metric and characteristic system passed")

R,B,h = [S.Function(k)(y) for k in ("R","B","h")]
gam = S.diag(R*S.exp(2*B),R*S.exp(-2*B))
ch,rc = christoffel_and_ricci(gam,[x,y])
K = -S.exp(2*B)/R*(2*D(B,y)**2+D(B,y)*D(S.log(R),y)+D(B,y,2)+D(S.log(R),y,2)/2)
assert all(S.simplify(rc[i,j]-K*gam[i,j])==0 for i in range(2) for j in range(2))
X = S.diag(h,-h)
div = [S.simplify(sum(D(X[i,j],c)+sum(ch[i][i,k]*X[k,j]-ch[k][i,j]*X[i,k] for k in range(2))
                          for i,c in enumerate([x,y]))) for j in range(2)]
assert div[0]==0 and S.simplify(div[1]+D(h,y)+(2*D(B,y)+D(S.log(R),y))*h)==0
print("Independent intrinsic Gauss curvature and both divergence components passed")

D0,U,W0 = S.symbols("D U W")
Fp = ((D0**2-3)*U+D0*W0)/8
Fm = (-(D0**2-3)*U+D0*W0)/8
C = (D0**2-1)*W0+D0*(D0**2-4)*U
P = 2*D0**4-8*D0**2+3
assert S.simplify((D0**2-3)*D0*C-4*(P*Fp+3*Fm))==0
assert S.simplify((D0**2-3)*D0*C-4*(3*Fp+P*Fm))!=0
nu,tau = S.symbols("nu tau",positive=True)
U0 = S.cos(nu*tau)
W1 = nu*(nu**2+4)*S.sin(nu*tau)/(nu**2+1)
assert S.simplify(D(W1,tau,2)-W1+D(U0,tau,3)-4*D(U0,tau))==0
print("Signed two-channel identity, swapped-symbol negative test and kernel passed")

mp.mp.dps = 65
b = mp.mpf(1)/12
onehalf = mp.mpf(1)/2
normalization = mp.beta(onehalf,b)
j = mp.beta(onehalf,b+onehalf)/normalization
f = lambda w:mp.hyp2f1(b,onehalf,b+onehalf,-w)
J = lambda w:mp.hyp2f1(1+b,onehalf,b+onehalf,-w)
M = lambda w:onehalf/(onehalf+b)*mp.hyp2f1(1+b,onehalf+1,b+onehalf+1,-w)
assert abs(mp.sqrt(mp.mpf("1e32"))*J(mp.mpf("1e32"))-j)<mp.mpf("1e-16")
print("Lapse rate ratio", mp.nstr(j**(-2),18))
for w in [mp.mpf(0)]+[mp.mpf(10)**n for n in range(-16,17)]:
    assert abs(f(w)-J(w)-w*M(w))<mp.mpf('1e-55')
    assert abs(mp.diff(f,w)+b*M(w))<mp.mpf('1e-55')
    assert j/2<mp.sqrt(1+w)*J(w)<2
print("34 transition scales checked")
B = lambda z,t:t**(-b)*f(z/t)
Bz = lambda z,t:-b*t**(-b-1)*M(z/t)
Bt = lambda z,t:-b*t**(-b-1)*J(z/t)
phi = lambda z,t:-(z+t)*(z*Bz(z,t)**2+t*Bt(z,t)**2)/b
for v0 in (30,500,5000,50000,1000000):
    v = mp.mpf(v0)
    t = v**(-6)
    for z in (mp.mpf(0), t/4, t, t*32, mp.mpf(1)):
        for derivative,expected in ((mp.diff(lambda a:phi(a,t),z), 2*(z+t)*Bz(z,t)**2),
                                    (mp.diff(lambda a:phi(z,a),t), 2*(z+t)*Bt(z,t)**2)):
            assert abs(derivative/expected-1)<mp.mpf("1e-37")
        assert abs(mp.diff(lambda u:B(z,u**(-6)),v)*2*mp.sqrt(v)/J(z/t)-1)<mp.mpf("1e-42")
print("50 independent lapse constraints and 25 power-law derivatives passed")

# Transition profile at c=1 with c'=1, c''=0. Exponentially small
# corrections are excluded here, as in the asymptotic calculation.
print("v     contraction/sqrt(v)     log(r^2 |K|)   log(r^4 |div X|^2)")
for v0 in (10**4,10**5,10**6,10**8):
    v=mp.mpf(v0)
    t=v**(-6)
    B0=mp.sqrt(v)*f(1)
    By=mp.sqrt(v)*mp.diff(f,1)
    Byy=mp.sqrt(v)*mp.diff(f,1,2)
    h0=J(1)/(2*mp.sqrt(v))
    hy=mp.diff(J,1)/(2*mp.sqrt(v))
    Ry=onehalf
    Ryy=-onehalf**2
    logK=2*B0+mp.log(abs(2*By**2+By*Ry+Byy+Ryy/2))
    logE=2*B0+mp.log(2*t)+2*mp.log(abs(hy+(Ry+2*By)*h0))
    contraction=mp.sqrt(2)*(B(0,t)-B(1,t))
    assert contraction>mp.sqrt(v) and logK>mp.sqrt(v) and logE>mp.sqrt(v)
    print(v0,*(mp.nstr(a,10) for a in (contraction/mp.sqrt(v),logK,logE)))
print("Transition distortion checks passed")

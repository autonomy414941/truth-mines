"""Exact checks for the exceptional endpoint construction."""
import sympy as S
z,t,x,y = S.symbols("z t x y", real=True)
c = z,t,x,y
A, B = (S.Function(n)(z,t) for n in ("A","B"))
R = z+t
D = S.diff
g = S.Matrix([[0,A,0,0],[A,0,0,0],[0,0,R*S.exp(2*B),0],[0,0,0,R*S.exp(-2*B)]])
I = range(4)
gi = g.inv()
C = [S.Matrix(4,4,lambda j,k:S.simplify(sum(
    gi[i,l]*(D(g[l,j],c[k])+D(g[l,k],c[j])-D(g[j,k],c[l]))/2
    for l in I))) for i in I]
Ric = S.Matrix(4,4,lambda i,j:S.simplify(sum(
    D(C[k][i,j],c[k])-D(C[k][i,k],c[j])+sum(
        C[k][k,l]*C[l][i,j]-C[k][j,l]*C[l][i,k] for l in I) for k in I)))
for i in range(2):
    assert S.simplify(Ric[i,i]-1/(2*R**2)-D(A,c[i])/(A*R)+2*D(B,c[i])**2)==0
assert S.simplify(Ric[0,1]+D(S.log(A),z,t)-1/(2*R**2)+2*D(B,t)*D(B,z))==0
assert all(Ric[i,j]==0 for i in I for j in I if max(i,j)>1 and i!=j)
epd = 2*R*D(B,z,t)+D(B,z)+D(B,t)
for j in (2,3):
    assert S.simplify(Ric[j,j]/g[j,j]-(-1)**(j+1)*epd/(R*A))==0
assert S.simplify(D(2*R*D(B,t)**2,z)+2*D(B,z)*D(B,t)-2*D(B,t)*epd)==0
print('All Ricci components and compatibility passed')

n,q = S.symbols('n q',positive=True)
ansatz = t**(n+q)*z**(-n-S.Rational(1,2))
action = S.simplify((2*R*D(ansatz,z,t)+D(ansatz,z)+D(ansatz,t))/ansatz)
coeff = -(2*n+2*q-1)*(n-S.Rational(1,2))/(2*n*(n+q))
assert S.simplify(action+2*n*(n+q)/t+(2*n+2*q+1)*(n+S.Rational(1,2))/z)==0
assert S.simplify(-2*n*(n+q)*coeff-(2*n+2*q-1)*(n-S.Rational(1,2)))==0
qs = S.Rational(4,9)
la = 1-2*qs
assert qs/la==4 and (qs+la)/la==5
alpha = S.exp(-2*qs**2/la*t**(-la))
assert S.simplify(D(alpha,t)/alpha-2*qs**2*t**(2*qs-2))==0
print('Series recurrence, comparison lapse, and logarithmic powers passed')

# General angular two-metric and graph derivatives. Coordinates are u,T,Z1,Z2.
a,b,d,L,e,h,Q,Ht,H1,H2 = S.symbols('a b d L e h Q Ht H1 H2',nonzero=True)
ang = S.Matrix([[a,b],[b,d]])
p = S.Matrix(S.symbols('p1 p2'))
others = S.Matrix(2,3,S.symbols('j0:6'))
xp = L*ang.inv()*p
v0 = p.dot(xp)/2
variations = (p.T*others + S.Matrix([[h*e/L,0,0]]))
J = S.Matrix([[1,0,0,0],[v0,*variations]]).col_join(xp.row_join(others))
gi = S.diag(S.Matrix([[0,-L],[-L,0]]),ang)
# First transform to u,T,Z. Then Q=(u-1)h(T,Z).
j = S.eye(4)
j[0,:] = S.Matrix([[1/h,-Q*Ht/h**2,-Q*H1/h**2,-Q*H2/h**2]])
gref = S.diag(S.zeros(1),others.T*ang*others)
gref[0,1] = gref[1,0] = -e
gref[1,1] += 2*e*Q*Ht/h
for i,H in enumerate([H1,H2],2):
    gref[1,i] += e*Q*H/h
    gref[i,1] += e*Q*H/h
assert (j.T*J.T*gi*J*j - gref).applyfunc(S.cancel)==S.zeros(4)
print('Full pullback with angular derivatives and reciprocal h passed')

# Numerical stress tests on the two cut-off regimes and the thin wedge.
# These use only the scalar overlap data, not the characteristic ODE proof.
import math

def cutoff(t):
    if t<=1:
        return 0.,0.
    if t>=2:
        return 1.,0.
    z1, z2 = t-1, 2-t
    e1, e2 = math.exp(-1/z1),math.exp(-1/z2)
    return e1/(e1+e2), e1*e2*(z1**-2+z2**-2)/(e1+e2)**2

count = 0
for log in (8,12,21,40,80,100):
    r = math.exp(-log)
    for T in (0.01,0.,-r/2,-r,-1.02*r,-1.5*r,-1.98*r,-2*r,-3*r,-r**(1/3),-r**(1/4)):
        chi, slope = cutoff(-T/r)
        w=T**6*chi
        rho=math.sqrt(r*r+w)
        ell=-math.log(rho)
        B0=rho*rho/ell**2
        BT=(6*T**5*chi-T**6*slope/r)
        F=-w+T*B0
        ht=B0-BT+T*(1+1/ell)/ell**2*BT
        assert ht >= B0*(1-1e-12) and ht < 7*rho**(5/3)
        assert .49*rho**2<r*r/2-F<1.03*rho**2
        assert ell**-4/ht <= 1.001/(r*log)**2
        count+=1
print(f'{count} angular and time scales passed')

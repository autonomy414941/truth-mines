"""Exact polynomial checks for MolienZeros.md. Run in Python 3 with SymPy."""
from pathlib import Path
import sympy as s

if not __debug__:
    raise RuntimeError("Run without -O")

N=4096
# log 2<7/10 and log(6144*N^3)<34, both by lower Taylor bounds for exp.
assert sum(s.Rational(7,10)**i/s.factorial(i) for i in range(6))>2
assert 2*N*7<147*560
assert sum(s.Integer(34)**i/s.factorial(i) for i in range(50))>6144*N**3
assert 3*N==192*64
X=s.Rational(1,16)
assert 1-2*s.Rational(7,8)*X+X**2<=(1-3*X/4)**2
print("Counterexample inequalities passed")

Z,y,E,x=s.symbols('Z y E x')
D=(1-Z**2)*(1-Z**3)*(1-Z**4)

def reduce_fraction(expression,modulus,variable):
    numerator,denominator=s.fraction(s.cancel(expression))
    return s.rem(numerator*s.invert(denominator,modulus,variable),modulus,variable)

# Load the printed coefficient vectors, so a typographical error is detected.
source=Path(__file__).with_name("MolienZeros.md").read_text()
table=source.split("Omitted high coefficients are zero.")[1].split("In particular P_0")[0]
rows=[list(map(int,l.split())) for l in table.splitlines() if l.strip()]
assert [l[0] for l in rows]==list(range(9))
P=[sum(c*Z**j for j,c in enumerate(l[1:])) for l in rows]
R=[0]*24
for w in (1,3,5):
    modulus=y**(2*w)-Z
    G=(1-y**2)/s.prod(1-y**(w-j) for j in range(-5,6,2) if j!=w)
    A=reduce_fraction(G,modulus,y)
    for i in range(len(R)):
        R[i]+=s.rem(y**(2*i)*A,modulus,y).subs(y,0)
Q=[s.cancel(D*c) for c in R]
assert all(s.expand(q-p)==0 for q,p in zip(Q,P))
poly=s.Poly((E-Z)*(E**3-Z)*(E**5-Z),E)
for a in range(len(Q)-9):
    assert s.expand(sum(poly.nth(i)*Q[a+i] for i in range(10)))==0
assert s.expand(P[0]-s.cyclotomic_poly(18,Z))==0
assert s.cancel(P[0]/D-(1-Z**18)/s.prod(1-Z**j for j in (2,4,6,9)))==0
for p in P[:4]:
    assert s.cancel(p-Z**6*p.subs(Z,1/Z))==0
delta=P[4]-Z**6*P[4].subs(Z,1/Z)
assert reduce_fraction(delta/(2*Z*P[0].diff(Z)),P[0],Z)==s.Rational(1,6)
print("Nine initial vectors, recurrence, zeta ratio and radial coefficient passed")

# Trace of x^m in Q[x]/(U8) is sum over the four nodes.
U=[s.Integer(1),x+1]
for i in range(3):
    U.append(s.expand(x*U[-1]-U[-2]))
assert U[4]==x**4+x**3-3*x**2-2*x+1
assert s.gcd(U[4],U[4].diff(x))==1
def algebra_trace(p):
    return sum(s.Poly(s.rem(x**j*p,U[4],x),x).nth(j) for j in range(4))
# b_j=(2-x_j)/9
assert [algebra_trace((2-x)*u) for u in U]==[9,0,0,0,0]
assert U[4].subs(x,-1)==0
print("Gauss quadrature passed")

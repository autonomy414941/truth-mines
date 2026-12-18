# Same count with fully generic lower-order terms (all quadratics/cubics/linear), leading term axisymmetric H4.
import sympy as sp, random, sys, itertools
x,y,z=sp.symbols('x y z'); random.seed(int(sys.argv[1]))
R=lambda: sp.Rational(random.randint(-50,50),37)
mons=[x**a*y**b*z**c for a in range(4) for b in range(4) for c in range(4) if 1<=a+b+c<=3]
low=sum(R()*m for m in mons)
r2=x**2+y**2
Phi=low+sp.Rational(3,16)*(3*r2**2-24*r2*z**2+8*z**4)
G=sp.groebner([sp.diff(Phi,v) for v in (x,y,z)],x,y,z,order='grevlex')
lms=[sp.Poly(g,x,y,z).monoms(order='grevlex')[0] for g in G.exprs]
cnt=sum(1 for a in range(30) for b in range(30) for c in range(30) if not any(a>=m[0] and b>=m[1] and c>=m[2] for m in lms))
print('generic lower-order terms: finite complex solutions =',cnt)

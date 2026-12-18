# Count finite complex solutions of grad Phi = 0 for random rational (mu, lam, al) via a Groebner basis.
import sympy as sp, random, sys
x,y,z=sp.symbols('x y z')
random.seed(int(sys.argv[1]))
mu,lam,al=[sp.Rational(random.randint(-50,50),37) for _ in range(3)]
be,nu=sp.Rational(15,8),sp.Rational(3,16)
r2=x**2+y**2
Phi=mu*(r2-2*z**2)+lam*z+al*(2*z**3-3*z*r2)+be*(x**3-3*x*y**2)+nu*(3*r2**2-24*r2*z**2+8*z**4)
G=sp.groebner([sp.diff(Phi,v) for v in (x,y,z)],x,y,z,order='grevlex')
# count standard monomials
lms=[sp.Poly(g,x,y,z).monoms(order='grevlex')[0] for g in G.exprs]
cnt=0
for a in range(30):
    for b in range(30):
        for c in range(30):
            if not any(a>=m[0] and b>=m[1] and c>=m[2] for m in lms): cnt+=1
print('params',mu,lam,al,'finite complex solutions (with multiplicity):',cnt)

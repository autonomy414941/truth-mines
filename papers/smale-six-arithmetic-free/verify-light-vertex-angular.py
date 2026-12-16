from sympy import Rational as Q, Poly, cos, diff, expand, pi, simplify, sin, symbols
def check(ok):
    if not ok:
        raise RuntimeError("vertex angular identity failed")
u,r,q,A,B,H,k,v,theta=symbols("u r q A B H k v theta", positive=True)
g=1/(2*r*sin(u/2))-cos(u)/r
T=cos(u/2)*(8*sin(u/2)**3-1)/(4*r*sin(u/2)**2)
check(simplify(diff(g,u)-T)==0)
check([simplify(diff(g,u,2).subs(u,a)) for a in (pi/3,pi,5*pi/3)]
      ==[9/(4*r),-7/(8*r),9/(4*r)])
s=1-2*q*q
eliminant=Poly((1-8*q**3)**2*(A*A+B*B+2*A*B*(4*s**3-3*s))
               -64*r*r*q**6*(4*s*s-1)**2,q)
check(eliminant.degree()==14 and expand(eliminant.LC()+16384*r*r)==0)
# Tangential-pair limit, v>0; the v<0 component is its reflection.
D=-9*k*r**3*cos(3*theta)-1/(r*v**3)
check(diff(D,v)==3/(r*v**4))
print("indirect angular term, three nondegenerate roots, degree-14 eliminant and tangential scales checked")

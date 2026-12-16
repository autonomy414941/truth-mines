"""Exact symbolic coefficient checks for the angular and binary limits."""
from sympy import Matrix, Rational, diff, expand, simplify, symbols

R, X, Y, z, t, A, B, C = symbols("R X Y z t A B C", positive=True)
V = ((R+t*X)**2+(t*Y)**2)**(-Rational(1,2))
p3 = expand(diff(V,t,3).subs(t,0)*R**4)
p4 = expand(diff(V,t,4).subs(t,0)*R**5)
assert p3 == -6*X**3+9*X*Y**2
assert p4 == 24*X**4-72*X**2*Y**2+9*Y**4
# The theta-independent quadratic field has no third/fourth derivatives.
Bvec=Matrix([-6*X**2+3*Y**2,6*X*Y])
assert expand(Bvec.dot(Bvec))==36*X**4+9*Y**4
Kinv=R**3/3
quartic=expand(p4/(96*R**5)-Kinv*Bvec.dot(Bvec)/(32*R**8))
# On the unit circle: X^4=(3+4 cos2+cos4)/8,
# Y^4=(3-4 cos2+cos4)/8, X^2Y^2=(1-cos4)/8.
assert simplify(sum(quartic.coeff(X,i).coeff(Y,4-i)*R**5*sgn/8
                    for i,sgn in ((4,1),(2,-1),(0,1))))==Rational(5,64)
assert Rational(-6-9,4)==-Rational(15,4)
# Equilateral binary test Hessian with mass fractions A/(A+B), B/(A+B).
u=Matrix([Rational(1,2), (3**Rational(1,2))/2])
v=Matrix([-Rational(1,2), (3**Rational(1,2))/2])
H=3*(A*u*u.T+B*v*v.T)/(A+B)
assert simplify(H.trace())==3
assert simplify(H.det()-Rational(27,4)*A*B/(A+B)**2)==0
assert H.subs(A,B)==Matrix.diag(Rational(3,4),Rational(9,4))
assert simplify(Rational(36,25)*4/27)==Rational(16,75)
print("Exact cubic mode, balanced quartic 5/64, and binary Hessian identities pass.")

"""Exact contraction resolving the exceptional binary Hessian limit."""
import sympy as S
r=S.sqrt
e=S.Matrix([r(11),-1])/r(12)
f=S.Matrix([1,r(11)])/r(12)
a=(1+r(33)/15)/2
b=1-a
v1=S.Matrix([S.Rational(1,2),r(3)/2])
v2=S.Matrix([-S.Rational(1,2),r(3)/2])
H=3*(a*v1*v1.T+b*v2*v2.T)
assert S.simplify(H*e-S.Rational(3,5)*e)==S.zeros(2,1)
assert S.simplify(H*f-S.Rational(12,5)*f)==S.zeros(2,1)
B112=S.simplify(sum(m*(3-15*(v.dot(e))**2)*v.dot(f) for m,v in ((a,v1),(b,v2))))
assert B112==2*r(11)/15
R,B111,B122=S.symbols("R B111 B122", positive=True)
y1=-R**5*S.Matrix([B111,B112])/6
D2=S.Matrix([[6*y1[0],-3*y1[1]],[-3*y1[1],-3*y1[0]]])/R**4
C=S.simplify(R*S.Matrix([[B111,B112],[B112,B122]])-D2)
assert S.simplify(C-R*S.Matrix([[2*B111,B112/2],[B112/2,B122-B111/2]]))==S.zeros(2)
print("Exceptional binary Hessian splitting: exact nonzero off-diagonal coefficient.")

from sympy import I, Matrix, expand, simplify, symbols
def require(ok):
    if not ok:
        raise RuntimeError("anisotropic elimination identity failed")
x,y,q,c,r,u,v=symbols('x y q c r u v', nonzero=True)
z=-x-y
require(expand((x**3+y**3+z**3)**3-27*(x*y*z)**3)==0)
X=(q+1/q)/2
Y=(q-1/q)/(2*I)
Q=Matrix([[X,Y],[Y,-X]])
require(expand(X*X+Y*Y)==1)
D=Matrix([[u,v],[v,-u]])
L=c*Matrix.eye(2)+r*Q
g=expand((L*D-D*L)[0,1])
require(simplify(g-r*((v+I*u)*q+(v-I*u)/q))==0)
print("cubic eliminant and zero-constant commutator checked")

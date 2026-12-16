from sympy import Matrix, Rational as Q, sqrt, eye, zeros, simplify, expand, symbols, binomial
def require(test):
    if not test:
        raise RuntimeError("exact algebra check failed")
L=sqrt(3)/3
h=L+Q(3,2)
v=[Matrix([1,0]),Matrix([-Q(1,2),sqrt(3)/2]),Matrix([-Q(1,2),-sqrt(3)/2])]
V=Matrix.vstack(*v)
J=Matrix([[0,-1],[1,0]])
R=Matrix.vstack(*(J*x for x in v))
P=Matrix(6,6,lambda i,j: Q(1,3) if i%2==j%2 else 0)
D=V*V.T/3
O=R*R.T/3
S=eye(6)-P-D-O
K=L*eye(6)
for j in range(3):
    for i in range(j):
        W=zeros(2,6)
        W[:,2*i:2*i+2]=eye(2)
        W[:,2*j:2*j+2]=-eye(2)
        d=v[i]-v[j]
        K+=L/3*W.T*(d*d.T-eye(2))*W
require((K-L*(P+3*D+Q(3,2)*S)).applyfunc(simplify)==zeros(6))
# The Euler supported pair-end/middle energies after normal elimination.
G=Matrix([[1,-1,0],[-1,2,-1],[0,-1,1]])+Q(1,8)*Matrix([[1,0,-1],[0,0,0],[-1,0,1]])
e=Matrix([1,-2,1])
A=Matrix([-1,0,1])
require(G*e==3*e and G*A==Q(5,4)*A)
require(1+2*Q(12,5)==Q(29,5) and 1-Q(12,5)==-Q(7,5))
k=Q(15,8)
require(simplify(-Q(3,2)*k*k*(5/(29*h)+5/(7*h)))!=0)
# Cubic Taylor term of the triangular restricted potential.
x,y=symbols('x y')
t=Matrix([x,y])
cubic=expand(sum((5*d.dot(t)**3-3*d.dot(t)*(x*x+y*y))/2 for d in v))
require(cubic==k*(x**3-3*x*y*y) or expand(cubic-k*(x**3-3*x*y*y))==0)
print("heavy slice, Euler normal modes, and restricted cubic identity verified")

"""Exact Dirac bilinears and angular determinant identities in dimension four."""
import sympy as s
from sympy import I, Matrix, eye, zeros, expand

g = [
    Matrix([[0,0,I,0],[0,0,0,I],[I,0,0,0],[0,I,0,0]]),
    Matrix([[0,0,1,0],[0,0,0,1],[-1,0,0,0],[0,-1,0,0]]),
    Matrix([[0,I,0,0],[I,0,0,0],[0,0,0,-I],[0,0,-I,0]]),
    Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]])]
ch = g[0]*g[1]*g[2]*g[3]
sigma = [a*ch for a in g]+[ch]


def comm(a,b):
    return a*b-b*a


def lift(m):
    # Spin(5) acting on the Dirac module, in Euclidean coordinates.
    return sum((m[i,j]*sigma[i]*sigma[j] for i in range(5)
                for j in range(i+1,5)),zeros(4))/2


def bilinears():
    for i in range(5):
        assert sigma[i].H==sigma[i]
        for j in range(5):
            assert sigma[i]*sigma[j]+sigma[j]*sigma[i]==2*int(i==j)*eye(4)
    x,y = [s.symbols(name+'0:4',real=True) for name in ('x','y')]
    v = Matrix(x)+I*Matrix(y)
    b = [(v.H*M*v)[0].expand() for M in sigma]
    assert expand(sum(t*t for t in b)-(v.H*v)[0]**2)==0
    for i in range(4):
        assert comm(g[i],ch)==2*sigma[i]
        for j in range(4):
            assert comm(g[i],sigma[j])==-2*int(i==j)*ch
    print("unit bilinear and its derivatives checked")


def spin_lift():
    basis=[]
    for i in range(5):
        for j in range(i+1,5):
            m=zeros(5)
            m[i,j],m[j,i]=1,-1
            basis.append(m)
            z=lift(m)
            assert z.H==-z
            assert comm(z,sigma[i])==-sigma[j] and comm(z,sigma[j])==sigma[i]
            if j==4:
                assert 2*z==g[i]
            else:
                assert 2*z==-g[i]*g[j]
    for m in basis:
        for n in basis:
            assert comm(lift(m),lift(n))==lift(comm(m,n))
    a,b = s.symbols("a b",real=True)
    m = a*basis[0]+b*basis[7]  # (0,1), (2,3)
    spin_det = lift(m).det()
    assert expand(16*spin_det-(a*a-b*b)**2)==0
    assert expand(16*spin_det-(m**4).trace()+(m**2).trace()**2/4)==0
    print("Lie bracket and determinant checked")


def angular_pencil():
    # A rotation with only off-block 2 by 2 coefficients has equal
    # frequencies exactly when the rows have equal norm and are orthogonal.
    A = Matrix(2,2,s.symbols("u0:4",real=True))
    m = zeros(5)
    m[:2,2:4],m[2:4,:2] = A,-A.T
    R=A*A.T
    assert expand(16*lift(m).det()-(R[0,0]-R[1,1])**2-4*R[0,1]**2)==0
    for sign in (1,-1):
        P=(eye(4)+sign*sigma[0])/2
        assert P.trace()==2
        # On the fixed radial eigenspace the three tangential Clifford
        # generators give the quaternion relations up to orientation.
        for j in (1,2,3):
            assert comm(g[j],P)==zeros(4)
            assert (g[j]*P).trace()==0
        assert g[1]*g[2]*g[3]*P==-sign*P
    print("angular singular values and radial eigenspaces checked")


if __name__=="__main__":
    bilinears()
    spin_lift()
    angular_pencil()

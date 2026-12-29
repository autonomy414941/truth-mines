"""Algebra of the vertical orbit, rotation on the screen and symbol reduction."""
from random import Random
from sympy import Matrix as M, I, Rational as R, diag, eye, zeros, symbols, expand

rng=Random(715113)


def require(v,label):
    if not v:
        raise AssertionError(label)


def screen():
    c,d,x=symbols('c d x',real=True)
    A=M([[0,0,-c],[0,0,-d],[c,d,0]])/2
    p,q,u,v,w=symbols('p q u v w')
    Y=M([[p,u,v],[u,q,w],[v,w,-p-q]])
    Z=A*Y-Y*A
    L=-2*I*M([Z[0,0],Z[1,1],Z[0,1],Z[0,2],Z[1,2]]).jacobian([p,q,u,v,w])
    G=diag(2,2,2,2,2)
    G[0,1]=G[1,0]=1
    require(L.conjugate().T*G==G*L,'Hermitian spin term')
    expected=x*(x**2-(c*c+d*d))*(x**2-4*(c*c+d*d))
    require(expand((x*eye(5)-L).det()-expected)==0,'five spin weights')


def geometry():
    # Arbitrary first orbit block jets at criticality, second jets
    # satisfying the vacuum orbit trace equation with Euclidean base jet.
    g=diag(-1,1,1)
    n=M([1,1,0])
    s=M([0,0,1])
    for r in range(25):
        a=[]
        for i in range(2):
            y=M(3,3,lambda a,b:rng.randrange(-5,6))
            y+=y.T
            y[0,0]-=(n.T*y*n)[0]
            require((n.T*y*n)[0]==0,'critical point')
            a.append(y)
        H=sum((y*g*y-y*(g*y).trace()/2 for y in a),zeros(3))
        # Direct contraction in the orbit Ricci tensor using the mixed
        # Christoffel symbols. Horizontal Christoffels are zero at the point.
        def conn(b,i,j): # order: orbit indices, base indices
            if b<3 and (i<3)!=(j<3):
                return (g*a[max(i,j)-3])[b,min(i,j)]/2
            if b>=3 and i<3 and j<3:
                return -a[b-3][i,j]/2
            return 0
        ric=-H/2+M(3,3,lambda i,j:sum(
              conn(k,i,j)*conn(l,k,l)-conn(k,l,j)*conn(l,i,k)
              for k in range(5) for l in range(5)))
        require(ric==zeros(3),'orbit vacuum')
        tr=sum((2*n.T*y*g*y*n)[0] for y in a)-(n.T*H*n)[0]
        sq=0
        for j,y in enumerate(a):
            c=(s.T*y*n)[0]
            R1=sum(s[b]*n[i]*conn(b,i,j+3) for i in range(3) for b in range(3))
            R2=sum(s[b]*n[i]*conn(j+3,i,b) for i in range(3) for b in range(3))
            require(2*R1==c and 2*R2==-c,'rotation rate')
            sq+=c**2
        require(sq==tr,'vacuum oscillator trace')


def correction():
    # Abstract noncommuting blocks. The inverse is only on the nonzero
    # subspace. Test with both signs among the frozen complementary modes.
    for j in range(12):
        def mat(n,m):
            return M(n,m,lambda a,b:rng.randrange(-3,4))
        def sym(n):
            A=mat(n,n)
            return A+A.T

        f=M.vstack(mat(5,3),zeros(10,3))
        B=diag(*([0]*5+[-1,2]*5))
        G=diag(*([0]*5+[-1,R(1,2)]*5))
        P=eye(15)-B*G
        L=sym(15)
        L-=P*L*P
        H=sym(15)
        g=-G*L*f+P*mat(15,3)
        r=-G*(L*g+H*f)
        require(B*g+L*f==zeros(15,3),'first correction')
        require(B*r+L*g+H*f==P*(H-L*G*L)*f,'second correction')
        require(g.T*B*g+g.T*L*f+f.T*L*g+f.T*H*f==
                f.T*(H-L*G*L)*f,'effective pairing')


if __name__=='__main__':
    screen()
    geometry()
    correction()
    print('Exact five spin weights, 25 orbit Ricci traces and 12 indefinite block tests passed')

"""Clifford and frame tests for the spinor obstruction at a doubly spinning ring nut."""
import sympy as s
from sympy import Matrix as M,eye,I,zeros,kronecker_product as kron
from itertools import product,combinations
def eq(e):
    for c in list(e) if isinstance(e,s.MatrixBase) else [e]:
        assert s.cancel(c)==0,s.factor(c)

X=M([[0,1],[1,0]])
Y=M([[0,-I],[I,0]])
Z=s.diag(1,-1)
g=[I*kron(a,b) for a,b in [(X,eye(2)),(Y,eye(2)),(Z,X),(Z,Y)]]
E=eye(4)
axes=range(4)
for a,b in product(axes,repeat=2):
    eq(g[a]*g[b]+g[b]*g[a]+(2*E if a==b else zeros(4)))
A=g[0]*g[1];B=g[2]*g[3]
H=g[0]*g[2];J=g[1]*g[3]
swap=(g[0]-g[2])*(g[1]-g[3])
cycle=E+g[1]*g[2]+g[2]*g[3]+g[3]*g[1]
frames=dict(quarter=(E+A,[2,-1,3,4]),other=(E+B,[1,2,4,-3]),
            flip=(J,[1,-2,3,-4]),swap=(swap,[3,4,1,2]),
            cycle=(cycle,[1,3,4,2]),p12=(A,[-1,-2,3,4]),
            p13=(H,[-1,2,-3,4]),p23=(g[1]*g[2],[1,-2,-3,4]))
for name,(U,move) in frames.items():
    for a,i in enumerate(move):
        eq(U*g[a]-s.sign(i)*g[abs(i)-1]*U)
    assert U.det()!=0
def Riem(a,c,d):
    pairs=list(combinations(axes,2))
    M0=s.diag(c+a,-c/2,-c/2,-c/2,-c/2,c-a)
    for i,j,v in [(0,5,d),(1,4,d/2),(2,3,-d/2)]:
        M0[i,j]=M0[j,i]=v
    def comp(i,j,k,l):
        if i==j or k==l:return 0
        return s.sign(j-i)*s.sign(l-k)*M0[pairs.index(tuple(sorted((i,j)))),pairs.index(tuple(sorted((k,l))))]
    return s.MutableDenseNDimArray([comp(*ind) for ind in product(axes,repeat=4)],(4,4,4,4))
def pushR(R,move):
    inv=[next((i+1)*s.sign(m) for i,m in enumerate(move) if abs(m)==j+1) for j in axes]
    def term(*ind):
        js=[inv[i] for i in ind]
        return s.prod(s.sign(j) for j in js)*R[tuple(abs(j)-1 for j in js)]
    return s.MutableDenseNDimArray([term(*ind) for ind in product(axes,repeat=4)],(4,4,4,4))
def spin(R,i,j):
    return -sum((R[a,b,i,j]*g[a]*g[b] for a,b in combinations(axes,2)),zeros(4))/2
h,c,d=s.symbols('h C D')
R=Riem(h,c,d)
for i,j in product(axes,repeat=2):
    eq(sum(R[z,i,z,j] for z in axes)-(h if i==j and i<2 else -h if i==j else 0))
for i,j,k,l in product(axes,repeat=4):
    eq(R[i,j,k,l]+R[i,k,l,j]+R[i,l,j,k])
for name,(U,move) in frames.items():
    Q=pushR(R,move)
    if name!='cycle':
        assert Q==Riem(-h if name=='swap' else h,c,d)
    else:
        W=Riem(0,c,d)
        W1=pushR(W,move)
        W2=pushR(W1,move)
        assert W+W1+W2==s.MutableDenseNDimArray.zeros(4,4,4,4)
F=spin(R,0,2)
eq(F-(c*H-d*J)/4)
eq(spin(R,1,2)-A*F)
A2=s.symbols("q:4")
K=H*s.diag(*A2)
eq((E+A)*K-(A*K)*(E+A))
eq((E+B)*K-(B*K)*(E+B))
eq(K*A+A*K)
eq(K*B+B*K)
eq(K.det()-s.prod(A2))
eq(swap*K+H*s.diag(A2[0],A2[2],A2[1],A2[3])*swap)
eq(J*K-H*s.diag(*reversed(A2))*J)
eq((K*(A*K)-(A*K)*K).det()-16*s.prod(A2)**2)
if __name__=='__main__':
    print("4D Clifford matrices, eight signed permutations, spin curvature OK")
    print("Both Weyl halves, cyclic sum and projective commutator determinant OK")
    print("I J H J13", A,B,H,J,sep='\n')
    print("swap",swap,"cycle",cycle)
    print("spin diag",-H*F)
    for i,C in enumerate(g): print('gamma',i,C)

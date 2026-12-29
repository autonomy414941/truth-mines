"""Two cubic Maxwell obstructions. Exact symbolic rational calculation."""
import sympy as S
from itertools import combinations,product
n=4
I=range(n)
x=S.symbols('x:4')
a,b,c,d=x
def need(q):
    if not q:raise ArithmeticError
def shift(p,i,t=1):return S.sympify(p).subs(x[i],x[i]+t)
def D(p,i):return (shift(p,i)-shift(p,i,-1))/2
def grad(p,i):return shift(p,i)-p
def div(p,i):return p-shift(p,i,-1)
def delta(q,i):
    return S.expand(sum(div(q[j,i],j) for j in I))
def curl(q,i,j,k):
    return S.expand(grad(q[j,k],i)+grad(q[k,i],j)+grad(q[i,j],k))
def vmax(q):
    need(all(delta(q,i)==0 for i in I))
    need(all(curl(q,*J)==0 for J in combinations(I,3)))
def check(cube):
    q=S.zeros(n);T=S.zeros(n);H=S.zeros(n)
    pot=(a*b*(a*a-b*b)/6+a*b/12 if cube else
         (a**4-6*a*a*b*b+b**4)/24-b*b/12)
    for i in I:
        q[i,2]=S.expand(grad(pot,i));q[2,i]=-q[i,2]
    if cube:
        A=[(1,2,0),(2,0,1),(0,1,2)]
    else:
        A=[(0,2,0),(1,2,1),(3,2,3)]
    for (i,j,k),h in zip(A,[2,-1,-1]):
        T[i,j]=x[k]*S.Rational(h,3);T[j,i]=-T[i,j]
    H[A[0][0],2]=1;H[2,A[0][0]]=-1
    vmax(q);vmax(T);vmax(H)
    def center(p,i,j):
        for k in I:
            if cube!=(k in (i,j)):
                p=(p+shift(p,k,1 if cube else -1))/2
        return S.expand(p)
    L=S.Matrix(n,n,lambda i,j:center(q[i,j],i,j))
    E=S.expand(sum(D(L[i,2],i) for i in I))
    W=S.expand(D(L[1,2],0)+D(L[2,0],1)+D(L[0,1],2))
    need((E,W)==((0,S.Rational(1,2)) if cube else (S.Rational(1,2),0)))
    def inner(U,V):return sum(U[i,j]*V[i,j] for i,j in combinations(I,2))
    def polar(U,V):
        ans=0
        for i in I:
            for h in (-1,1):
                X,Y=[M.applyfunc(lambda z:shift(z,i,h)-z) for M in [U,V]]
                ans+=inner(X,Y)-S.Rational(3,2)*inner(X,H)*inner(Y,H)
        return S.expand(ans)
    need(polar(T,T)==0)
    need(polar(T,L)==-S.Rational(1,3))
    print("cube" if cube else "site","centered divergence and curl",E,W,
          "affine cost",polar(T,T),"mixed",2*polar(T,L))
if __name__=='__main__':
    check(False);check(True)

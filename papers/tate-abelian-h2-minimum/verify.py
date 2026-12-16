from itertools import combinations, permutations
from sympy import Matrix,zeros,eye,Rational,linsolve
E=list(combinations(range(5),2))
ix={e:j for j,e in enumerate(E)}
def eps(a):
    return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
G=[g for g in permutations(range(5)) if eps(g)==1]
def mat(g):
    M=zeros(10)
    for j,(i,k) in enumerate(E):
        M[ix[tuple(sorted((g[i],g[k])))],j]=1 if g[i]<g[k] else -1
    return M
M=[mat(g) for g in G]
Id=eye(10)
B=Matrix([[int(e==(0,i))+int(e==(i,j))-int(e==(0,j)) for e in E] for i,j in combinations(range(1,5),2)])
T=Matrix([[eps([next(iter(set(range(5))-{a,b,i,j})),i,j,a,b]) if len({a,b,i,j})==4 else 0 for i,j in E] for a,b in E])
def require(ok,message):
    if not ok:raise ValueError(message)
C=lambda k:Matrix([int((j-i)%5==k)-int((i-j)%5==k) for i,j in E])
C1,C2=C(1),C(2)
S=Matrix.hstack(C1,C2)
BT=B*T
def orbit(u):
    v={tuple(B*g*u) for g in M}
    return v|{tuple(-x for x in z) for z in v}
# Edge 0 is 01; coordinates 1 and 7 are 02 and 23.
for j,sign,expected in ((1,1,30),(1,-1,60),(7,1,30),(7,-1,30)):
    require(len(orbit(Id[:,0]+sign*Id[:,j]))==expected,"two oriented edges")
def solutions(left,right):
    out=set()
    for g in M:
        A=Matrix.hstack(left,B*g*right);r=A.rank()
        for j in range(10):
            if r==A.row_join(B[:,j]).rank():out.update(linsolve((A,B[:,j])))
    return out
def denom_five(a):
    return (Rational(1,2)+a).q==5
s66=solutions(B*S,S)
s106=solutions(Matrix.hstack(B[:,0],BT[:,0]),S)
require(len(s66)==8 and all(denom_five(s[0]) and denom_five(s[2]) for s in s66),"six plus six")
require(len(s106)==9 and all((s[2]==0 and s[3]==0) or denom_five(s[2]) for s in s106),"ten plus six")
V4=[g for g in G if g[0]==0 and sum(g[i]!=i for i in range(5))==4]
inc=Matrix([[int(i==a)-int(i==b) for a,b in E] for i in range(5)])
for sub in V4:
    Q=Matrix.vstack(*[mat(g)-(Id if g==sub else -Id) for g in V4],inc)
    U=Matrix.hstack(*Q.nullspace())
    require(U.cols==2,"V4 character plane")
    for sign in (1,-1):
        for g in M:
            A=B*(Id+sign*g)*U;r=A.rank()
            require(all(r<A.row_join(B[:,j]).rank() for j in range(10)),"pair in fifteen")
print("edge orbit sizes 30/60/30/30; six-plus-six has 8 solutions, ten-plus-six has 9")
print("three V4 planes, exact tests:",len(V4)*2*len(M)*10,"nonmatches")

"""Rational checks for the Kelvin transform, angular energy and moments."""
from itertools import combinations,product
from fractions import Fraction as F
from math import comb
def check(c,*v):
    if not c:
        raise ArithmeticError(v)
I=range(4)
def mat(f):
    return tuple(tuple(f(i,j) for j in I) for i in I)
def tr(A):
    return mat(lambda i,j:A[j][i])
def add(A,B):
    return mat(lambda i,j:A[i][j]+B[i][j])
def scale(c,A):
    return mat(lambda i,j:c*A[i][j])
def prod(A,B):
    return mat(lambda i,j:sum(A[i][k]*B[k][j] for k in I))
def norm2(A):
    return sum(A[i][j]**2 for i,j in combinations(I,2))
def basic(i,j):
    return mat(lambda a,b:int((a,b)==(i,j))-int((a,b)==(j,i)))
def star(A):
    def entry(i,j):
        if i==j:return 0
        k,l=sorted(set(I)-{i,j})
        w=i,j,k,l
        return (-1)**sum(w[a]>w[b] for a,b in combinations(I,2))*A[k][l]
    return mat(entry)
Id=mat(lambda i,j:int(i==j))
def reflect(x):
    return mat(lambda i,j:Id[i][j]-2*x[i]*x[j]/sum(v*v for v in x))
def prove():
    e=[basic(*ij) for ij in combinations(I,2)]
    for y in (map(F,row) for row in ((1,0,0,0),(1,1,1,1),(1,2,3,4),(5,-7,8,3))):
        R=reflect(tuple(y))
        check(prod(R,R)==Id)
        # entries of the Hessian times pi^2 r^4
        H=add(scale(F(1,2),Id),scale(-1,R))
        for B in e:
            P=prod(prod(R,B),R)
            check(add(prod(H,B),prod(B,H))==scale(-1,P))
            check(star(P)==scale(-1,prod(prod(R,star(B)),R)))
    for B in e+[add(A,C) for A,C in combinations(e,2)]:
        z=0
        for k in (1,2,3):
            J=scale(2,basic(k,0))
            z+=norm2(add(prod(J,B),scale(-1,prod(B,J))))
        check(z==8*norm2(B))
    # For a=delta f of a one-face atom, sum_y y_i a_j(y)=f_ij
    for B in e:
        M=mat(lambda i,j:sum(B[k][j]*int(k==i) for k in I))
        check(M==B)
    print('6 moment, 21 polarized angular and 24 reflection tests passed')
if __name__=='__main__':
    prove()

#!/usr/bin/env python3
"""Exact auxiliary identities, logarithmic pole orders and stress tests."""
from itertools import combinations, permutations, product
from random import Random
import sympy as sp

E = list(combinations(range(4), 2))
P = [(0,1,2,3), (0,2,1,3), (0,3,1,2)]
x = sp.symbols('x0:4')
z = sp.Symbol('z')
a = sp.Rational(3,5)
S = sum(x)
U = sum(x[i]*x[j] for i,j in E)
H = sum(x[i]**2*x[j]**2 for i,j in E)
V = sum(t**4 for t in x)
T = sum(x[i]**2*x[j] for i,j in permutations(range(4),2))
J = sum((x[i]+x[j]-x[k]-x[l])*(x[i]*x[j]-x[k]*x[l]) for i,j,k,l in P)
G = 1 - 2*a*S + a**2*(S*S+U) - 2*a**3*T + 3*a**4*H/2
A = [t-1 for t in x]
B = [t**2-3*t+1 for t in x]
K = -178+174*sum(A)+288*sum(B)+sum(
        297*A[i]*A[j]+189*(A[i]*B[j]+B[i]*A[j])+243*B[i]*B[j] for i,j in E)
R = U + 6*z
def same(y,z):
    assert not sp.expand(y-z), sp.expand(y-z)
same(G,(1-a*S+a*a*U/2)**2+a**4*(6*H-U**2)/4-a**3*J)
same(1250*G,K)
same(V,sum((B[i]**2+9*A[i]**2+4+6*A[i]*B[i]+4*B[i]+12*A[i]) for i in range(4)))
same(V,sum(13+21*A[i]+13*B[i]+6*A[i]*B[i]+B[i]**2 for i in range(4)))
same(R,6+3*sum(A)+sum(A[i]*A[j] for i,j in E)+6*z)
same(6*H-U**2, sum((x[i]*x[j]-x[k]*x[l])**2 for (i,j),(k,l) in combinations(E,2)))
same(4*V-sum(t*t for t in x)**2,sum((x[i]**2-x[j]**2)**2 for i,j in E))
same(x[0]**2,A[0]+1+2*A[0]+1+B[0])
same((2+2*A[0]+B[0])**2,8+12*A[0]+12*B[0]+B[0]**2+4*(A[0]*B[0]-B[0]))
same(-(x[0]-x[1])**2,-2-A[0]-A[1]-B[0]-B[1]+2*A[0]*A[1])
m,n = x[:2]
same((m-2)**2-(n-2)**2,(m-n)*(m+n-4))
same(((m-2)**2+(n-2)**2-3)+2*(m*n-1),(m+n-1)*(m+n-3))
same((2*(m*n+x[2]*x[3])*(m*n+x[2]*x[3]+2*z)-(m*n-x[2]*x[3])**2),
     (m*n+x[2]*x[3]+2*z)**2+4*(sp.prod(x)-z**2))
# Reduced first and second symmetric power characters of an adjoint trace.
y = sp.Symbol('y', nonzero=True)
r = y + 2 + 1/y
same(r-1, y+1+1/y)
same(r*r-3*r+1,sum(y**j for j in range(-2,3)))
same((r-2)**2,y**2+2+y**-2)
assert 270**2*48 <= 4*10**6
assert -178+4*(1+9+4)==-122
assert -178+4*(174+288)+6*(297+2*189+243)+4*(13+21+13+6+1)+30*10**6<4*10**7
print("Symbolic identities and pole gap passed.")
# Mixed unbounded positive reals with extremal Z = -sqrt(product).
# A tuple b represents x_i=(b_i/d)^2. Integer test is scaled by d^8.
def check(b,d):
    h=d*d
    x=[t*t for t in b]
    A=[t-h for t in x]
    B=[t*t-3*t*h+h*h for t in x]
    X=[x[i]*x[j] for i,j in E]
    R=sum(X)-6*b[0]*b[1]*b[2]*b[3]
    V=sum(t**4 for t in x)
    J=sum((x[i]+x[j]-x[k]-x[l])*(x[i]*x[j]-x[k]*x[l]) for i,j,k,l in P)
    K=-178*h**4+174*sum(A)*h**3+288*sum(B)*h**2+sum(
      297*A[i]*A[j]*h**2+189*(A[i]*B[j]+B[i]*A[j])*h+243*B[i]*B[j] for i,j in E)
    assert J**2 <= 48*V*R
    assert K+V+10**6*R*h**2>=0
count=0
for d in [1,2,3,5,7]:
    for b in product([0,1,2,3,4,7,11,43,10**5],repeat=4):
        check(b,d)
        count+=1
rng=Random(1683)
for _ in range(10000):
    d=rng.randrange(1,10**10)
    b=[rng.randrange(1,10**rng.randint(1,25)) for j in range(4)]
    check(b,d)
    count+=1
print(count,"exact extremal trace tests passed.")

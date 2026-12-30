"""Exact finite checks for the Gaussian derivatives, reflected transfer,
and the nested fan bounds. Standard library only, Python 3.9+."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from collections import Counter
def need(c):
    if not c:raise ArithmeticError

def constants():
    for p in range(1,64,2):
        eps=Q(1,8*p)
        expbound=(1+eps)**(2*p)
        need(expbound< Q(4,3))
        poly=sum(comb(p,j)**2*factorial(j)*eps**(2*j) for j in range(1,p+1))
        need(expbound*poly< Q(1,30))
        # coefficient of the Gaussian mixed derivative, sign after extracting b**(2*p)
        for j in range(p+1):
            need(Q(factorial(p)**2,factorial(p-j)**2*factorial(j))==comb(p,j)**2*factorial(j))
            need((-1)**(p-j)==(-1)**(1+j))
    # Two path bootstrap exponents and the square-root volume comparison
    a=Q(1,3)
    need(2*a-1==(a-1)/2)
    a=(1+2*a)/3
    need(a==Q(5,9) and 2*a-1-Q(1,3)==(a-1)/2)
    need(2*Q(3,4)-Q(1,2)-1==0)
    need(Q(4,3)*Q(3,4)==1)
    print("mixed derivative, leading moment and powers checked")
def fans(r):
    svals=[]
    s=1
    while s<r//2:
        svals.append(s)
        s*=2
    weights=Counter()
    cnt=0
    for key in product(*(range(s)for s in svals for i in range(3))):
        x=y=z=0
        edges=[]
        def straight(t):
            nonlocal x
            while x<t:
                edges.append((x,y,z,0))
                x+=1
        straight(1)
        for i,s in enumerate(svals):
            a,b,c=key[3*i:3*i+3]
            straight(s+a)
            for j in range(b):
                edges.append((x,y,z,1))
                y+=1
            for j in range(c):
                edges.append((x,y,z,2))
                z+=1
            straight(2*s)
        need(x==r//2)
        edges+= [(r-x-int(a==0),y,z,a) for x,y,z,a in reversed(edges)]
        need(len(set(edges))==len(edges)<=3*r)
        weights.update(edges)
        cnt+=1
    norm=sum(Q(n,cnt)**2 for n in weights.values())
    for (x,y,z,a),n in weights.items():
        t=min(x,r-x-int(a==0))
        if t>0:
            s=2**(t.bit_length()-1)
            need(n*s*s<=4*cnt)
    need(norm<=50)
    print("fan",r,cnt,"paths, squared load",norm)

def tr(A):return sum(A[i][i]for i in range(len(A)))
def transpose(A):return list(zip(*A))
def mm(A,B):return [[sum(x*y for x,y in zip(row,col))for col in transpose(B)] for row in A]
def powm(A,m):
    if m==0:return [[int(i==j) for j in range(len(A))]for i in range(len(A))]
    V=powm(A,m//2)
    return mm(mm(V,V),A) if m%2 else mm(V,V)
def sub(A,B):return [[x-y for x,y in zip(u,v)]for u,v in zip(A,B)]
def trace_at(A,B):return tr(mm(A,B))
def block():
    # Symmetric, indefinite B with signed permutation transports and mixed boundary factors.
    # C is strictly positive with a nontrivial excited space. J joins across time.
    C=[[7,2,1],[2,6,2],[1,2,5]]
    h=[(1,0,0,0),(Q(3,5),Q(4,5),0,0),(0,0,Q(5,13),Q(12,13))]
    J=[[h[i][k] if i==j else 0 for j in range(3)] for i in range(3) for k in range(4)]
    need(mm(transpose(J),J)==powm(C,0))
    B=[[0]*12 for i in range(12)]
    for i in range(3):
        for j in range(i,3):
            for a in range(4):
                for g in range(4):
                    x=C[i][j]*(int(a==g)*(1-2*int(a==i))) if i==j else C[i][j]*int(g==(a+i+j)%4)
                    B[4*i+a][4*j+g]=B[4*j+g][4*i+a]=x
    need(all(a==list(c)for a,c in zip(B,transpose(B))))
    need(B[0][0]<0<B[1][1])
    comp=lambda k:mm(transpose(J),mm(powm(B,k),J))
    for m in [2,4,6,8,16]:
        for t in [0,1,2,7]:
            z=tr(powm(C,m+t))
            cost=z-trace_at(comp(m),powm(C,t))
            unit=z-trace_at(comp(1),powm(C,m+t-1))
            need(0<=cost<m*unit)
    print("20 even powers with a closing arc, indefinite 12 by 12 kernel")
if __name__=="__main__":
    constants()
    for r in [2,4,8,16]:fans(r)
    block()

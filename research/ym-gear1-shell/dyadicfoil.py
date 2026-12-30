"""Scalar dyadic foil. Exact constants, two polynomial steps and peak tests.
The small polynomial instances check identities, not the asymptotic threshold.
Only standard Python. No Wilson zeros are assumed."""
from fractions import Fraction as F
from math import comb
def chk(ok):
    if not ok: raise ArithmeticError
def trim(P):
    while P and P[-1]==0:P.pop()
    return P
def add(P,Q):
    X=[0]*max(len(P),len(Q))
    for R in (P,Q):
        for i,c in enumerate(R):X[i]+=c
    return trim(X)
def neg(P):
    return [-c for c in P]
def mul(P,Q):
    V=[0]*(len(P)+len(Q)-1)
    for i,a in enumerate(P):
        for j,b in enumerate(Q):V[i+j]+=a*b
    return trim(V)
def power(P,n):
    if n==0:return [1]
    A=power(P,n//2);B=mul(A,A)
    return B if n%2==0 else mul(B,P)
def exactquo(P,Q):
    P=list(P);R=[0]*max(0,len(P)-len(Q)+1)
    while len(P)>=len(Q):
        j=len(P)-len(Q)
        R[j]=F(P[-1],Q[-1])
        P=add(P,neg(mul([0]*j+[R[j]],Q)))
    chk(not P)
    return trim(R)
def identity(T):
    x=[0,1];v=[1,-1];P=[];H=[]
    for i in range(T):
        P=add(P,mul([comb(2*T-1+i,i)],power(x,i)))
        H=add(H,mul([comb(3*T-1,i)],mul(power(x,i),power(v,3*T-1-i))))
    chk(H==mul(power(v,2*T),P))
    chk(H[0]==1 and not any(H[1:T]) and H[T]==-comb(3*T-1,T))
def clearing(k,p,jump):
    # Homogenize in y. y changes to (k/(k+1))^2 y or to y^2.
    q=[1,1];T=k*p
    if jump:
        A=[0,0,4];d=4;U=[1,0,1]
    else:
        A=[0,1-F(k,k+1)**2];d=1;U=[1,F(k,k+1)**2]
    B=power(q,d);C=add(B,neg(A))
    L=power(q,k)
    G=add(L,[-1])
    H=add(power(L,p),mul([F(-1,2)],power(G,p)))
    S=[]
    for i in range(T):
        S=add(S,mul([comb(2*T+i-1,i)],mul(power(A,i),power(B,T-1-i))))
    W=mul(H,mul(power(C,2*T),S))
    R=exactquo(W,power(U,2*T))
    h=T+d*(3*T-1)
    chk(len(W)==h+1 and W[0]==R[0]==1)
    Z=add(power(q,h),neg(W))
    chk(not any(Z[:p]) and Z[p]==F(k**p,2))
    return len(W)-1
def constants():
    k=256; m=128; c=F(1,1000)
    # Zero-free neighborhood for S_T
    chk(F(2,3)*(F(9,8)+F(5,2)*c)**3<F(24,25))
    chk(F(2,3)*F(9,8)**3<F(95,100))
    chk(8*F(95,100)**(k-1)<F(1,1000))
    chk(4*F(1,128)**2/F(127,128)**4<c and F(2,k*127)<c)
    chk(F(24,256*k)<c)
    # Geometry, univariate coefficient positivity and denominator budgets
    chk(F(1,512)*F(1,2)*F(1,2)*F(4,5)**2>F(1,4096))
    chk(256*4096**2==2**32)
    chk(13*2*(k+1)<32*k)
    # Compare the transition exponents
    chk(25*(k+1)<k*k)
    chk(2*(1-F(4,k))>F(3,2))
    chk(1+F(3,2)+F(9,8)+F(27,48)>4)
    chk((1-F(2,k))**k>F(1,9) and 1-F(18,m)>F(3,4))
    chk(F(101,100)*F(4,3)**2*4<8)
    chk(8*F(1,10)**(2*m)<F(1,4)**(2*m))
    # Finite sample of the two transition inequalities with exact rational y.
    for k in (256,257,320):
        for y in (F(0),F(1,1000),F(4,k),F(1,5),F(1,2),1-F(4,k),F(1),F(3)):
            g=1-F(1,1)/(1+y)**k
            h=1-F(1,1)/(1+F(k,k+1)**2*y)**(k+1)
            z=1-F(1,1)/(1+y*y)**(k+1)
            if y<=1:chk(h<=g)
            if y<=1-F(4,k):chk(z<=g*g)
            else:chk((1<<k)*(1-g)<=9)
if __name__=="__main__":
    for T in range(1,17):identity(T)
    print("binomial identities through T=16")
    for jump in (False,True):
        print("jump",jump,"exact numerator degrees",
              [clearing(k,p,jump)for k,p in ((2,2),(3,2),(2,4),(4,4))])
    constants()
    print("denominators, geometry, two transitions, scalar recurrence: checked")

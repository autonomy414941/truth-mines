"""Relative spatial replication. Rigorous scalar calculations.
Use reps3.py separately for the initial all-integer implication."""
from fractions import Fraction as F
from math import factorial
def need(x):
    if not x:raise ArithmeticError
def ex(x,n=80):
    x=F(x);p=sum(x**j/factorial(j) for j in range(n+1))
    if not (0<=x<n+2):raise ValueError
    return p,p+x**(n+1)/factorial(n+1)/(1-x/(n+2))
def certificate():
    eps=F(1981,100000);r=26*eps
    need(2+23*eps*F(16,15)<F(5,2))
    n=192;Q=3072
    need(2*Q==n*32)
    v=F(10,26)*n**3*r**32
    # log(1+exp(-6)) >= 1/(exp(6)+1)
    need(v<1/(ex(6)[1]+1))
    m=6*n
    h=F(6,1000)
    need(F(6,m)+F(1,28*Q)<h)
    D=F(299,100)
    need(D<ex(F(11,10))[0])
    need((1-h)*(m-F(11,10))>10)
    lo=D*(1-h*F(11,10))*(1-F(1,2)/ex(10)[0])-D/ex(6)[0]
    hi=2*ex(F(74,n-1))[1]
    need(lo>hi)
    need(D**3<27*(1-1/ex(10)[0]))
    print('short log bound',float(v))
    print('power lower, upper',float(lo),float(hi))
    print('relative doubling factor',float(D**3/(1-1/ex(10)[0])))
    # Extreme shape multiplier y in [1,2]. Worst case for upper d=1.495*y is y=2.
    print('all axes',float((D/2)**3/(1-1/ex(10)[0])))
if __name__=='__main__':certificate()

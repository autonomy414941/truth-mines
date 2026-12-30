"""Exact polynomial checks for the slow-profile example. Standard Python."""
from fractions import Fraction as Q
from math import comb
def plus(*ps):
    return [sum((p[i] for p in ps if i<len(p)),Q(0)) for i in range(max(map(len,ps)))]
def mult(a,b):
    return plus(*([Q(0)]*i+[v*w for w in b] for i,v in enumerate(a)))
def der(p):return [(i+1)*x for i,x in enumerate(p[1:])]
def scale(c,p):return [c*x for x in p]
def value(p,t):return sum(x*t**i for i,x in enumerate(p))
def lower(p):
    A=[]
    n=len(p)-1
    for j in range(10):
        t=Q(3*j,50);d=Q(3,50)
        b=[sum(comb(k,i)*p[k]*t**(k-i)*d**i for k in range(i,n+1))for i in range(n+1)]
        A.append(min(sum(b[i]*Q(comb(k,i),comb(n,i))for i in range(k+1))for k in range(n+1)))
    return min(A)
def check():
    p=scale(Q(1,100),[100,-397,650,-680,498,-195])
    d=scale(Q(1,4),mult([1,-2,1],der(p)))
    pp=mult(p,p)
    A=plus(scale(4,mult([0,1,-1],der(d))),scale(8,d),scale(8,pp))
    if not (lower(A)>Q(3,1000) and lower(scale(-1,d))>Q(1,60)
        and value(p,Q(3,5))<0 and value(p,Q(1,3))>Q(1,5)):
        raise ArithmeticError("polynomial")
    t=Q(1,5)
    f,g=value(p,t),4*value(d,t)**2
    if not Q(1,20)<6*f*value(A,t)<Q(3,50)<Q(3,2)*g:
        raise ArithmeticError("local gap")
    # 3 integral_0^6 s p(s/(s+4))^2 ds = 48 integral_0^.6 t p(t)^2/(1-t)^3 dt.
    # Polynomial part of the inverse cubic through order 60. The tail is
    # bounded by summing a geometric series with ratio <= 5/8.
    m=60;t=Q(3,5)
    q=mult(pp,[comb(i+2,2) for i in range(m+1)])
    upper=48*sum(x*t**(i+2)/(i+2)for i,x in enumerate(q))
    tail=48*t*t/2*comb(m+3,2)*t**(m+1)*Q(8,3)
    cost=upper+tail+Q(1,5000)
    if not (Q(3,5)*Q(m+4,m+2)<=Q(5,8) and cost<Q(1081,1000)<Q(12,11)):
        raise ArithmeticError("action")
    print("slack",float(lower(A)),"local",float(6*f*value(A,Q(1,5))),float(Q(3,2)*g),"action/pi^2 <",float(cost))
if __name__=="__main__":check()

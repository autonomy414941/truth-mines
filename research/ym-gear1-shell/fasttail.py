"""Finite checks for the derivative and continuation arithmetic."""
from fractions import Fraction as Q
from math import factorial, comb
from itertools import combinations,product
def check(c,*vs):
    if not c:
        raise ArithmeticError(vs)
def exponents():
    check(Q(9,10)*Q(19,50)>Q(1,3))
    check(Q(9,10)+Q(19,50)>Q(6,5))
    check(Q(3,4)<Q(9,10)**2)
    check(Q(9,10)*Q(107,100)<1)
    check(Q(101,100)*Q(104,100)<Q(107,100))
    for n in range(24,401):
        f=n+3
        k=(f+5)//2
        check(k<n)
        for m in range(24,f+1):
            j=(m+5)//2
            check(m+4<=2*j<=m+5 and 2*j-24<=m-19)
        j=(n+5)//2
        check(comb(2*j,j)*(2*j+1)>=4**j)
        check(factorial(j)**2*2**n<=factorial(n)*(n+6)**6)
    for j,k in product(range(201),repeat=2):
        s=Q(2*j+1,2)
        check((s+2+k)*abs(s-k)>1)
    print('moment induction and radial factors checked')
def chainrule():
    # Bell coefficients by partitions of n labels, all derivatives <= 1
    row=[1]
    for n in range(1,15):
        row=[0]+[row[i-1]+(i*row[i] if i<len(row) else 0)
                 for i in range(1,n+1)]
        # coefficient z^n of (exp(z)-1)^k
        for k in range(1,n+1):
            z=sum((-1)**(k-i)*comb(k,i)*i**n for i in range(k+1))
            check(row[k]*factorial(k)==z)
    print('normalized chain coefficients checked')
def minarea():
    # All square neighbors of one dual square in Z^4
    E=[tuple(int(i==j) for j in range(4)) for i in range(4)]
    def plus(x,y,s=1):return tuple(a+s*b for a,b in zip(x,y))
    def face(x,i,j):
        return frozenset(((x,i),(x,j),(plus(x,E[j]),i),(plus(x,E[i]),j)))
    def others(e,f):
        x,i=e
        return {face(plus(x,E[j],s),i,j) for j in range(4)
                if j!=i for s in (-1,0)}-{f}
    p=face((0,)*4,0,1)
    opp=0
    for a,b in combinations(p,2):
        x=others(a,p);y=others(b,p)
        check(len(x)==len(y)==5 and not x&y)
        if a[1]==b[1]:
            opp+=1
            for q,r in product(x,y):check(not q&r)
    check(opp==2)
    print('dual neighbor and opposite-edge pairs checked')
if __name__=='__main__':
    exponents();chainrule();minarea()

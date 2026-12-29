"""Two-variable Bernstein audit for the quaternion triangle."""
from fractions import Fraction as F
from math import comb
def need(q):
    if not q:raise ArithmeticError
class P(dict):
    def __init__(self,q):
        super().__init__(q if isinstance(q,dict) else {(0,0):q})
    def __add__(self,q):
        z=P(self)
        for i,y in P(q).items():z[i]=z.get(i,0)+y
        return z
    __radd__=__add__
    def __mul__(self,q):
        z=P({})
        for (i,j),a in self.items():
            for (k,l),b in P(q).items():
                key=(i+k,j+l)
                z[key]=z.get(key,0)+a*b
        return z
    __rmul__=__mul__
    def __sub__(self,q):return self+P(q)*(-1)
    def __rsub__(self,q):return P(q)+self*(-1)
def triangle(y,q,l,d):
    r=(1-q*q)*F(1,2)
    w=1+y*y
    return (1-l)*w*w-4*d*y*y-(1+r)*w*((1-y*y-l*w)*q+2*y*r)
def net(p):
    p={(i,j):z for (i,j),z in p.items() if z}
    need(min(i for i,j in p)>=2)
    p={(i-2,j):z for (i,j),z in p.items()}
    n=max(i for i,j in p);m=max(j for i,j in p)
    return [[sum(z*F(comb(i,k)*comb(j,l),comb(n,k)*comb(m,l)) for (k,l),z in p.items())
                           for j in range(m+1)] for i in range(n+1)]
def split(row):
    l=[];r=[]
    while row:
        l.append(row[0]);r.append(row[-1])
        row=[(x+y)*F(1,2) for x,y in zip(row,row[1:])]
    return l,r[::-1]
def verify(B,n=0):
    if all(v>=0 for row in B for v in row):return 1
    need(n<36)
    return sum(verify(list(zip(*M)),n+1) for M in zip(*(split(row) for row in B)))
def check(m,Y,l,d):
    m,Y,l,d=map(F,[m,Y,l,d])
    need(0<=Y<=1 and m*(1+Y*Y)<=2*Y and (1-l*l>=m*m))
    need(l>=0 and d>0 and 1-l>=F(5,3)*d*m*m)
    x=P({(1,0):1});z=P({(0,1):1})
    H=0
    for u,v in ((x,x*z),(x*z,x)):
        if m==1:
            H+=verify(net(triangle(u*F(1,2),1-v,l,d)))
            H+=verify(net(triangle(1-u*F(1,2),v,l,d)))
        else:
            H+=verify(net(triangle(u*Y,1-v,l,d)))
    print(m,Y,l,d,H)
if __name__=='__main__':
    check('1','1','0','.25')
    check('.605','.33682','0','.291')
    check('.605','.33682','.4','.035')
    check('.3195','.16406','0','.3118')
    check('.3195','.16406','.2','.250')
    check('.3195','.16406','.3','.203')
    check('.3195','.16406','.4','.139')
    check('.3195','.16406','.45','.0965')
    check('.3195','.16406','.5','.044')
    check('.3195','.16406','.53','.007')
    check('.0685','.0343','.6','.049')

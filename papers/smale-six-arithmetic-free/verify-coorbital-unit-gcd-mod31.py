#!/usr/bin/env python3
"""Independent arithmetic route (no SymPy) for an author gcd check."""
from itertools import combinations

P = 31

def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a

def add(a, b):
    n = max(len(a), len(b))
    return trim([(x+y) % P for x,y in zip(a+[0]*(n-len(a)), b+[0]*(n-len(b)))])

def sub(a, b):
    return add(a, [(-x) % P for x in b])

def mul(a, b):
    c = [0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] = (c[i+j]+x*y) % P
    return trim(c)

def prod(xs):
    a = [1]
    for x in xs:
        a = mul(a,x)
    return a

def power(a,n):
    return prod([a]*n)

def polynomial(omega):
    w = [[1],[omega],[0,1]]
    pairs = list(combinations(range(3),2))
    den = [prod([w[i],w[j],power(sub(w[i],w[j]),4)]) for i,j in pairs]
    a,b,c = [prod([power(add(w[i],w[j]),2),
                   *(d for l,d in enumerate(den) if l!=k)])
             for k,(i,j) in enumerate(pairs)]
    return sub(add(add(power(a,2),power(b,2)),power(c,2)),
               mul([2],add(add(mul(a,b),mul(a,c)),mul(b,c))))

def rem(a,b):
    while len(a)>=len(b):
        c = a[-1]*pow(b[-1],-1,P) % P
        a = sub(a,mul([0]*(len(a)-len(b))+[c],b))
    return a

assert (5**2+5+1) % P == 0 and 5*25 % P == 1
a = polynomial(5)
r = polynomial(25)
assert len(a)==len(r)==21 and not any(r[:3])
b = trim(r[::-1])
assert len(b)==18 and (a[-1],b[-1])==(5,6)
while b:
    a,b=b,rem(a,b)
assert mul(a,[pow(a[-1],-1,P)]) == [6,1]
print("Degree-preserving modular gcd is z-25 over F_31")

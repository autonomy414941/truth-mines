"""Exact Taylor majorization, including repeated links and tied endpoints.
All coefficients are integers or rational numbers. The marks are formal
increments. The test uses the absolute path model and optional signs.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial, prod, comb

def require(cond):
    if not cond:
        raise ArithmeticError("mark diagnostic failed")

def mul(x,y):
    z=Counter()
    for a,u in x.items():
        for b,v in y.items():
            z[tuple(i+j for i,j in zip(a,b,strict=True))]+=u*v
    return z

def monomial(e,variables):
    return tuple(int(j==e) for j in range(variables))

def delta(path,dim,signed):
    z=(0,)*dim
    P={z:1}
    for e,sgn in path:
        P=mul(P,{z:1,monomial(e,dim):sgn if signed else 1})
    require(P.pop(z)==1)
    return P

def test_word(marks,b,signed):
    # 3 possible link labels. Each occurrence links nearest bond indices
    # (one uniform bond for the length-one cyclic trace). Distinct labels
    # within an occurrence but repetitions allowed between occurrences.
    d=3
    mass=F(1,2**marks)
    avg=Counter()
    profiles=Counter()
    for sites in product(range(2),repeat=marks):
        w={(0,)*d:1}
        profile=[0]*d
        for i,(a,c) in enumerate(zip(sites,sites[1:]+sites[:1],strict=True)):
            path=[(a,1 if a!=c else -1)]
            if a!=c:
                path.append((2,(-1)**i))
            w=mul(w,delta(path,d,signed))
            for e,_ in path:
                profile[e]+=1
        for alpha,coef in w.items():
            require(sum(alpha)>=marks)
            require(abs(coef)<=prod(F(k**j,factorial(j)) for k,j in zip(profile,alpha,strict=True)))
            avg[alpha]+=mass*coef
        profiles[tuple(profile)]+=mass
    lhs=sum(u*u*prod(map(factorial,alpha))/b**sum(alpha) for alpha,u in avg.items())
    rhs=0
    for k,u in profiles.items():
        for t,v in profiles.items():
            J=sum(x*y for x,y in zip(k,t,strict=True))
            rhs+=u*v*sum(F(J,b)**h/factorial(h) for h in range(marks,2*marks+1))
    require(0<=lhs<=rhs)
    return lhs,rhs

def check_multiplicity():
    # On a degree two monomial at zero put b=1. The product-rule term
    # is 2. A set of labels with coefficients counted once gives 1.
    require(factorial(2)>1)
    # Consider r copies of a single link. The degree-j term in (1+v)^r
    # contributes j! * binom(r,j)^2. Summing Bernoulli overlaps valid
    # only for simple paths with one occurrence would underestimate this.
    for r in range(2,10):
        require(sum(factorial(j)*comb(r,j)**2 for j in range(1,r+1))>2**r-1)
    n=0
    for r,b in product(range(1,8),(1,2,5,17,256)):
        a,t=test_word(r,b,False)
        c,w=test_word(r,b,True)
        require(c<=a<=t==w)
        n+=2
    print(n,"exact weighted Taylor overlap tests passed")

def growth():
    # An obstruction to dropping the truncation degree restriction.
    # At fixed m/b, the last retained term (Crm/b)^r grows eventually.
    require((F(2,100))**2<1 and (F(200,100))**200>10**50)
    # Even though the good rank-one phase is exactly normalized at
    # s=1, the inverse square root is singular at zero. At X=1 the
    # naive scalar (1+v)^(-1) expansion has exploding Taylor norm.
    require(F(factorial(128),16**128)>10**50)
    print("high multiplicities and unrestricted derivative series rejected")

if __name__=="__main__":
    check_multiplicity()
    growth()
    print("MARK_CHECKS_OK")

"""Integer dimensions and dyadic summability exponents of the tail test."""
from itertools import combinations,product
from math import comb
from fractions import Fraction as Q
def check(c,*v):
    if not c:
        raise ArithmeticError(v)
def powers():
    for m in range(5,101):
        q=2*m-1
        check(q>4+m-1 and q>m+3)
        if m==5:t=Q(2)
        elif m==6:t=Q(3,4)
        elif m==7:t=Q(1,3)
        else:t=Q(0)
        small=4-Q(m+1,2)-t
        bulk=4-Q(m,2)-2+max(0,Q(3,2)-t)
        check(small<0 and bulk<0)
        if m<=8:print('order',m,'shell powers',small,bulk)
def dim(m):
    # dimension per color in the continuum polynomial space dP=delta P=0
    # exact rank over Q by Gaussian elimination
    forms=list(combinations(range(4),2))
    rows={}
    piv={}
    def add(k,j,u):rows.setdefault(k,{})[j]=Q(u)
    exps=[z for z in product(range(m+1),repeat=4) if sum(z)==m]
    for n,(z,(a,b)) in enumerate(product(exps,forms)):
        for j,v in enumerate(z):
            if not v:continue
            y=tuple(w-(k==j) for k,w in enumerate(z))
            if j==a:add((y,b),n,-v)
            elif j==b:add((y,a),n,v)
            else:add((y,tuple(sorted((j,a,b)))),n,(-1)**((a<j)+(b<j))*v)
    for u in rows.values():
        while u:
            k=min(u)
            t=u[k]
            if k not in piv:
                piv[k]={i:w/t for i,w in u.items()}
                break
            for i,w in piv[k].items():
                u[i]=u.get(i,0)-w*t
                if not u[i]:del u[i]
    v=len(forms)*len(exps)-len(piv)
    check(v==2*(m+1)*(m+3),m,v)
    return v
if __name__=='__main__':
    powers()
    print('Maxwell polynomial dimensions',list(map(dim,range(8))))

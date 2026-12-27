"""Check the ideal-by-ideal identity in the zero mode, without independence
assumptions on successive columns. We expand all lattices in a prescribed box
and tally companion matrices via their final row. For rank i < d, the
annihilator of the observed subgroup in the first d coefficients determines
the entire ideal I in the polynomial ring (there is a monic pivot of degree i).
"""
from picard15 import *
from collections import defaultdict

def tally(p,d,a,b):
    P=p**(a+b);H=p**b
    @cache
    def rows(V):
        return list(product(range(V),repeat=d))
    @cache
    def size(Hgens):
        z=(0,)*d
        S={z}
        for v in Hgens:
            s=z;prior=S.copy()
            while 1:
                s=tuple((x+y)%H for x,y in zip(s,v))
                if s in prior:break
                S.update(tuple((x+y)%H for x,y in zip(s,u)) for u in prior)
        return frozenset(S)
    @cache
    def lengths(S):
        n=next(i for i in range(d*b+1) if p**i==len(S))
        pn=sum(all(x*p%H==0 for x in v) for v in S)
        i=next(i for i in range(d+1) if p**i==pn)
        return n,i
    @cache
    def part(d,k):
        if k<0:return 0
        if d==0:return int(k==0)
        return part(d-1,k)+part(d,k-d)
    t=Counter();known=set();num=0;na=0
    for L,match,w in boxes(p,d,a,b):
        if w>a:continue
        V=L[0][0]
        f=sum(all((dot(R,v)-m)%V==0 for v,m in zip(L,match)) for R in rows(V))*(P//V)**d
        if not f:continue
        num+=1;na+=f
        S=size(tuple(v+(0,)*(d-len(v)) for v in L))
        n,i=lengths(S)
        k=n+w
        assert k>=0
        if i==d:
            assert k==0
            continue
        known.add(S)
        t[S,k]+=f
    histogram=Counter()
    for S in known:
        n,i=lengths(S)
        for k in range(a+1):
            expect=P**d//p**n*part(d-i,k)
            assert t[S,k]==expect,(p,d,a,b,i,k,n,expect,t[S,k])
            histogram[i]+=1
    print(p,d,a,b,num,na,len(known),histogram,flush=True)
    return len(known)*(a+1)
if __name__=='__main__':
    print(sum(tally(*pars) for pars in [
        (2,2,2,3),(3,2,2,2),(5,2,2,1),(2,3,2,2),(3,3,2,1),
        (2,4,1,2),(2,5,1,1)]),'identities')

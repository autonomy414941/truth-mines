"""Regenerate shallow witness allocations and certify exact digit rejection."""
from check_masks import initial_mask,h_residue
from check_deep_lifts import peval
from weighted_descent import initial_forms,show
from padic_lift import Ring
from itertools import product
from math import comb
from sympy import Poly, symbols

def allocations(n):
    mu=sorted({i*i%19 for i in range(1,10)})
    for i in range(n):
        for tail in product([0,*mu],repeat=n-i-1):
            yield (0,)*i+(1,)+tail

def single(mask,k):
    A,x=symbols('A x')
    a={20:1,19:0}
    for j in range(18,1,-1):
        if j==k:a[j]=A
        elif j<10 or mask>>(j-10)&1:
            a[j]=-sum(comb(i,j)*a[i] for i in range(j+1,21))
        else:a[j]=0
    a[1]=-1-sum(a[j] for j in range(2,19))
    H=sum(j*a[j] for j in a).expand()
    D=H.coeff(A);N=-H.subs(A,0)
    assert D!=0
    v={j:D*a[j].subs(A,0)+N*a[j].coeff(A) if hasattr(a[j],'subs')
       else D*a[j] for j in a}
    f=Poly(sum(v[j]*x**j for j in v),x,modulus=101)
    q=Poly(sum(comb(j,k)*v[j]*x**(j-k) for j in v if j>=k),x,modulus=101)
    assert (f.degree(),q.degree(),f.gcd(q).degree())==(20,20-k,0)
    return H

def main():
    for mask in [74,130,146,164,260,304,306,324,390,398]:
        ks=[k for k in range(10,19) if mask>>(k-10)&1]
        c=h_residue(initial_mask(mask),10)
        R=Ring(9,-c)
        H,_=initial_forms(mask,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),9,10)
        missing=[];num=0
        for V in allocations(len(ks)):
            if peval(show(H,10),(*V,0)):continue
            num+=1
            U=sorted(set(V)-{0})
            W={k:U.index(v) if v else None for k,v in zip(ks,V)}
            got=R.reject(mask,W,[1]*len(U),[(u,) for u in U],[10]+[9]*len(U),7)
            if not got:missing.append(V)
        expected={324:[(0,1,0)],398:[(0,0,1,0,0)]}.get(mask,[])
        assert missing==expected,(mask,missing)
        for vv in missing:
            k=next(k for k,v in zip(ks,vv) if v)
            print(mask,'singleton',k,str(single(mask,k)),flush=True)
        print(mask,num,'first-residue survivors; unclosed after coprimality: 0',flush=True)
    print('PASS: ten nontrivial shallow ramification masks',flush=True)
if __name__=='__main__':main()

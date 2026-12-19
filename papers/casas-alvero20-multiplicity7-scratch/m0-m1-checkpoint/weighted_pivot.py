"""Generate every weighted local initial form directly from Hasse descent."""
from math import comb


def initial_forms(mask, aliases, shift_weights, p_weight, cutoff,pivot=10):
    """Return (H1, Taylor-tail) strata as exact F_19 sparse dictionaries.

    Each nonzero witness is 1+d_i for the indicated alias. None means the
    exact center 1. A mask bit zero instead means the exact zero witness.
    The final variable is Y in f(1+Y)/Y^10 after stripping its low Taylor jet.
    A term is keyed by (weight, p-adic coefficient valuation, exponents).
    """
    assert 0 <= mask < 1<<(19-pivot) and p_weight > 0
    assert all(x > 0 for x in shift_weights)
    assert all(k in aliases for k in range(pivot,19) if mask>>(k-pivot)&1)
    modulus = 19**(1 + cutoff//p_weight)
    z = (0,)*len(shift_weights)
    def weight(e): return sum(x*y for x,y in zip(e,shift_weights))
    def push(target, src, factor, index=0, degree=0):
        for exponents, value in src.items():
            if weight(exponents)+degree*shift_weights[index] > cutoff:
                continue
            exp=list(exponents)
            exp[index]+=degree
            exp=tuple(exp)
            out=(target.get(exp,0)+factor*value)%modulus
            if out:
                target[exp]=out
            else:
                target.pop(exp,None)
    a=[{} for _ in range(21)]
    a[20][z]=1
    for k in range(18,1,-1):
        if k>=pivot and not (mask>>(k-pivot)&1):
            continue
        node=aliases.get(k)
        for j in range(k+1,21):
            for d in range(1+(j-k if node is not None else 0)):
                push(a[k],a[j],-comb(j,k)*comb(j-k,d),node or 0,d)
    h={z:19}
    for j in range(2,19):
        push(h,a[j],j-1)
    tail={}
    for i in range(21-pivot):
        for j in range(pivot+i,21):
            push(tail,a[j],comb(j,pivot+i),len(shift_weights)-1,i)
    def graded_form(polynomial):
        result={}
        for exp,n in polynomial.items():
            v=0
            while n%19==0:
                n//=19
                v+=1
            d=weight(exp)+p_weight*v
            if d<=cutoff:
                result[(d,v,exp)]=n%19
        return dict(sorted(result.items()))
    return graded_form(h),graded_form(tail)


def show(strata, weight):
    return {tuple(e):c for (w,_,e),c in strata.items() if w==weight}


def verify():
    a={10:0,11:1,12:2,16:3}
    h,q=initial_forms(71,a,[1]*5,6,9)
    assert show(h,7)=={(0,0,0,1,0):6,(0,0,1,0,0):13}
    assert show(q,9)=={
       (1,1,1,0,0):6,(1,2,0,0,0):16,(2,0,1,0,0):16,
       (3,0,0,0,0):1,(0,1,1,0,1):15,(0,2,0,0,1):2,
       (0,0,1,0,2):13,(0,0,0,0,3):18,(0,0,0,0,9):1}
    a={10:0,11:1,12:2,13:3,15:4,16:3}
    h,q=initial_forms(111,a,[1]*6,5,10)
    assert not any(w<7 for w,_,_ in h)
    assert show(h,7)=={(0,0,0,2,0,0):2,(0,0,1,1,0,0):10,
       (0,0,2,0,0,0):14,(0,0,0,1,1,0):5,(0,0,0,0,2,0):7}
    assert min(w for w,_,_ in q)==9
    assert show(q,9)[(0,0,0,0,0,9)]==1
    assert show(q,10)[(0,0,0,0,0,10)]==1
    print('PASS: generated 71 outer cubic, 111 simple-witness quadratic, and both upper-degree Taylor terms')
if __name__=='__main__': verify()

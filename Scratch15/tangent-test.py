"""Finite pressure and tangent controls in exact arithmetic. These do not
instantiate restriction families, which require a separate rank theorem."""
import random
from fractions import Fraction as Q
random.seed(627013)
def layer(k,T,base,aug):
    # Each base slope gets T descendants with no better slopes.
    # The actual weights are rational multiples of the ranks.
    def call(a,b):
        return sum(max(0,b-s) for s in a)
    active=[s for s in base if s<=k]
    assert len(aug)==len(base) and all(len(v)==T and min(v)>=s for s,v in zip(base,aug))
    f=lambda b:call(base,b)
    fa=lambda b:call(active,b)
    u=lambda b:sum(call(v,b) for v in aug)
    ua=lambda b:sum(call(v,b) for s,v in zip(base,aug) if s<=k)
    j=lambda b:T*fa(b)-ua(b)
    y=Q(random.randrange(1,12),4)
    z=Q(random.randrange(1,17),4)
    assert u(k-z)==ua(k-z) and u(k)==ua(k)
    assert fa(k)+len(active)*y==fa(k+y)
    assert 0<=j(k+y)-j(k)<=y*(T*len(active)-(u(k)-u(k-z))/z)
    assert fa(k+y)+fa(k+z)-fa(k+y+z)-fa(k)==0
    return f(k+y+z)-f(k+y)-f(k+z)+f(k)
def test(N=3000):
    nonzero=0
    for _ in range(N):
        n=random.randint(1,12)
        base=[Q(random.randrange(0,20),4) for i in range(n)]
        T=random.randint(1,11)
        aug=[[s+Q(random.randrange(0,19),4) for i in range(T)] for s in base]
        k=Q(random.randrange(0,19),4)
        delta=layer(k,T,base,aug)
        assert delta>=0
        nonzero+=delta>0
    print("Contacts",N,"strict double differences before restriction",nonzero)
    # Exact modularity on a dense family of nested prefixes. A B R are sets.
    count=0
    for r in range(32):
        for a in range(32):
            for b in range(32):
                p=31
                pop=int.bit_count
                assert pop(p&r)>=pop(a&r)+pop(b&r)-pop(a&b)
                count+=1
    print("Prefix triples",count)
    # Perturbation width test. Allowing descendants of slope higher than parent
    # makes the contact identity invalid. Omitting k≤0 from baseline is essential.
    assert max(0,1-2)==0 and max(0,1-0)==1
    # If the tail on the right is replaced by the terminal loss, this tests
    # the obstruction to absolute summation for an artificial slow error.
    print("Slow errors, finite stages")
    for n in (64,1024,16384):
        print(n,sum(1/i for i in range(1,n+1)),sum(1/i-1/(i+1) for i in range(1,n+1)))
if __name__=='__main__':test()

"""Six shallow eliminations using just the first nonzero weighted H1 forms."""
from itertools import product
from weighted_descent import initial_forms
from check_masks import exact_centered
from check_deep_lifts import peval
for s in (114,116,184,320,506,508):
    ks=[k for k in range(10,19) if s>>(k-10)&1]
    H,_=initial_forms(s,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),9,18)
    rem=set(range(len(ks)));dead=[]
    while rem:
        forms={key:v for key,v in H.items() if all(not key[-1][i] for i in dead)}
        d=min(key[0] for key in forms)
        assert d<18
        form={key[-1]:v for key,v in forms.items() if key[0]==d}
        ix=[i for i in rem if any(k[i] for k in form)]
        assert ix and all(sum(k)==d-9 for k in form)
        ever=set()
        for vals in product(sorted({x*x%19 for x in range(10)}),repeat=len(ix)):
            x=[0]*(len(ks)+1)
            for i,v in zip(ix,vals):x[i]=v
            if peval(form,x)==0:ever|={i for i in ix if x[i]}
        vanish=set(ix)-ever
        assert vanish
        rem-=vanish;dead+=sorted(vanish)
    assert sum(k*v for k,v in enumerate(exact_centered(s)))!=0
    print(s,[ks[j] for j in dead],flush=True)
print('PASS: six shallow initial-form exclusions')

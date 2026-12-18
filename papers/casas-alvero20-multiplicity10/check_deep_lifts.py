"""Deep integer-displacement and one-outer-witness lift certificates."""
from itertools import combinations, product
from padic_lift import Ring
from weighted_descent import initial_forms, show

def peval(terms,a):
    s=0
    for exponents,v in terms.items():
        c=v
        for x,p in zip(a,exponents):
            c=c*pow(x,p,19)%19
        s+=c
    return s%19


def test_deep71():
    ks=(10,11,12,16)
    H,Q=initial_forms(71,{k:i for i,k in enumerate(ks)},[1]*5,1,4)
    h,q=show(H,2),show(Q,4)
    data=[]
    for R in combinations(range(19),3):
        W=(0,*R)
        for a,b,c,d in product(range(4),repeat=4):
            if (1+13*W[c]+6*W[d])%19:continue
            t=tuple(W[j] for j in (a,b,c,d))
            if peval(h,(*t,0)) or any(peval(q,(*t,x)) for x in R):continue
            data.append((R,(a,b,c,d)))
    assert len(data)==6
    r=Ring(1,1)
    found=[]
    for R,L in data:
        W=dict(zip(ks,(i-1 if i else None for i in L)))
        ans=r.reject(71,W,[1]*3,[(x,) for x in R],[2,4,4,4],3)
        assert ans is not None
        found.append(ans[0])
    assert sorted(found)==[1,1,1,1,1,2]
    print('deep 71:',len(found),sorted(found),flush=True)


def test_deep111():
    ks=(10,11,12,13,15,16)
    H,Q=initial_forms(111,{k:i for i,k in enumerate(ks)},[1]*7,1,5)
    h,q=show(H,2),show(Q,5)
    pats=[]
    for j in range(4):
        pats.extend((1,1,2,1,j,i) for i in ([0,2,3,4] if j==3 else [0,2,3]))
        pats.extend((1,2,2,0,j,i) for i in ([1,2,3,4] if j==3 else [1,2,3]))
    r=Ring(1,1);n=0
    for L in pats:
        a=[0]*5
        def rec(i):
            nonlocal n
            if i==5:
                y=tuple(a[j] for j in L)
                if (7+11*y[3]+8*y[5])%19:return
                if peval(h,(*y,0)) or any(peval(q,(*y,t)) for t in a[1:]):return
                W=dict(zip(ks,(j-1 if j else None for j in L)))
                ans=r.reject(111,W,[1]*4,[(x,) for x in a[1:]],[2,5,5,5,5],1)
                assert ans and ans[0]==1
                n+=1;return
            for z in range(19):
                if z not in a[1:i]:
                    a[i]=z;rec(i+1)
        rec(1)
    assert n==78
    print('deep 111:',n,'rejected at first digit',flush=True)


def test_one_outer111():
    r=Ring(5,-13);ans=[]
    for d,c,fs in [(0,12,[1,9,12,16]),(0,14,[1,6,14,17]),(1,8,[0,2,3,8])]:
        for f in fs:
            q=(11*d+8*f)%19
            v=-7*pow(q,-1,19)%19
            roots=[1,c]
            if f and f not in roots:roots.append(f)
            W={10:1,11:1 if d else 2,12:2,13:1 if d else None,15:0,
               16:1+roots.index(f) if f else None}
            ax=r.reject(111,W,[1]+[2]*len(roots),[(1,)]+[(v*x%19,) for x in roots],
                        [7,9]+[13]*len(roots),4)
            assert ax and ax[0]==4
            ans.append(ax[1][0])
    assert ans==[17,7,14,9,3,12,6,10,1,18,16,12]
    print('111 H15 only exterior:',len(ans),'rejected at digit 4',flush=True)

if __name__=='__main__':
    test_deep71();test_deep111();test_one_outer111()

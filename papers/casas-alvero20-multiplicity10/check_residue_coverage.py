"""Check no residue extension adds points to the deep integral-shift tests."""
import sympy as S
from itertools import product,combinations
from weighted_descent import initial_forms,show

def expr(terms,X):
    return sum(v*S.prod(x**i for x,i in zip(X,key)) for key,v in terms.items())

def check(mask,r,hweight,eweight):
    X=S.symbols(f'x0:{r}');t=S.Symbol('t');W=(0,*X)
    ks=[k for k in range(10,19) if mask>>(k-10)&1]
    A=S.symbols(f'A0:{len(ks)}')
    hh,qq=initial_forms(mask,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),1,eweight)
    H0=expr(show(hh,hweight),(*A,t));Q0=expr(show(qq,eweight),(*A,t))
    perms=product(range(r+1),repeat=len(ks));n=pts=0
    for L in perms:
        if mask==111:
            seen=0
            for i in L:
                if i>seen+1:break
                seen=max(seen,i)
            else: i=-1
            if i!=-1:continue
        sub=dict(zip(A,[W[j] for j in L]))
        H=S.Poly(H0.subs(sub,simultaneous=True),*X,modulus=19).as_expr()
        q=Q0.subs(sub,simultaneous=True)
        u=next((x for x in X if H.coeff(x)),None)
        if u is None:
            assert H
            continue
        B=int(H.coeff(u));v=-(H-B*u)*pow(B,-1,19)
        L0=[x for x in X if x!=u]
        cmp=S.Poly(q-q.coeff(t,r)*S.prod(t-x for x in X),t)
        E=[S.expand(y.subs(u,v)) for y in cmp.all_coeffs()]
        G=S.groebner(E,*L0,modulus=19)
        if list(G)==[1]:continue
        assert G.is_zero_dimensional
        # A square-free split shape basis makes every geometric point rational.
        for co in [(1,2,3),(1,3,5),(1,5,7),(1,7,11),(2,7,11),(3,5,11)]:
            J=S.groebner([*G,t-sum(a*x for a,x in zip(co,L0))],*L0,t,modulus=19)
            Z=[];P=None
            for y in J:
                V=y.free_symbols & set(L0)
                if not V:P=S.Poly(y,t,modulus=19)
                elif len(V)==1 and y.coeff(next(iter(V)))==1:
                    Z.append(next(iter(V)))
            if len(Z)==len(L0) and P and P.gcd(P.diff()).degree()==0:
                assert all(g.degree()==1 for g,_ in P.factor_list()[1])
                n+=1;pts+=P.degree()
                break
        else:raise AssertionError((mask,L,'no split shape'))
    # 71 runs all labelled cases instead of normalizing root relabels.
    assert (n,pts)==((27,36) if mask==71 else (26,78)),(n,pts)
    print(mask,n,pts,'all geometric points rational',flush=True)
if __name__=='__main__':
    check(71,3,2,4);check(111,4,2,5)

"""Other arithmetic branches for exact multiplicity eleven."""
import sympy as S
from weighted_descent import initial_forms,show
from padic_lift import Ring
from itertools import product

p=19
a,b,c,d,e,f,x=S.symbols('a b c d e f x')
def expr(F,X):return sum(v*S.prod(z**k for z,k in zip(X,key)) for key,v in F.items())

def verify_m2():
    P=S.Poly(x**8+7*x-8,x,modulus=p)
    assert P.diff().eval(1)%19
    h,_=initial_forms(99,{10:None,11:0,15:1,16:0},[1]*3,7,9)
    assert S.Poly(expr(show(h,9),(b,e,x)).subs(b,1)-11*e*e-16*e,e,modulus=p).is_zero
    assert P.eval(2)%19
    h,_=initial_forms(275,{10:None,11:0,14:1,18:2},[1]*4,7,8)
    H=expr(show(h,8),(b,c,d,x)).subs(b,1)
    G=S.groebner([c*P.as_expr().subs(x,c),d*P.as_expr().subs(x,d),H],c,d,modulus=p)
    assert list(G)==[c-1,d-1]
    print('mu11 m2: both masks reduce to at most three witnesses',flush=True)

def deep_zero_a(s,r,o):
    # Exclude all integral-displacement Vieta tuples with fixed center order 10,
    # before doing any enumeration of field-valued points.
    X=S.symbols(f'v0:{r}');T=S.Symbol('T');nodes=(0,*X)
    ks=[k for k in range(10,19) if s>>(k-10)&1]
    U=S.symbols(f'U0:{len(ks)}')
    H,Q=initial_forms(s,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),1,o)
    H=expr(show(H,2),(*U,T));Q=expr(show(Q,o),(*U,T))
    n=0
    for tail in product(range(r+1),repeat=len(ks)-1):
        L=(0,*tail)
        if s==111:
            seen=0
            for i in L:
                if i>seen+1:break
                seen=max(seen,i)
            else:i=-1
            if i!=-1:continue
        sub=dict(zip(U,[nodes[i] for i in L]));n+=1
        h=S.Poly(H.subs(sub,simultaneous=True),*X,modulus=p).as_expr()
        u=next((z for z in X if h.coeff(z)),None)
        if u is None:
            assert h
            continue
        v=int(h.coeff(u));sol=-(h-v*u)*pow(v,-1,p)
        q=S.expand(Q.subs(sub,simultaneous=True))
        C=S.Poly(q-q.coeff(T,r)*S.prod(T-x for x in X),T)
        G=S.groebner([S.expand(z.subs(u,sol)) for z in C.all_coeffs()],*[z for z in X if z!=u],modulus=p)
        assert list(G)==[1],(s,L,list(G))
    print('mu11 deep',s,n,'unit systems',flush=True)

def last_simple():
    R=Ring(5,7)
    for c,roots,defect in [(0,[14,1],13),(2,[14,1,2],7)]:
        z={10:None,11:0,12:2 if c else None,13:1,15:0,16:1}
        assert R.reject(111,z,[1]*len(roots),[(x,) for x in roots],[7]+[9]*len(roots),1)==(1,(defect,))
    print('mu11 111: two simple exterior points fail the first correction',flush=True)
if __name__=='__main__':
    verify_m2();deep_zero_a(71,3,4);deep_zero_a(111,4,5);last_simple()

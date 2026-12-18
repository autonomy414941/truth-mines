"""Generate and certify all inner-cluster residue calculations."""
import sympy as S
from itertools import product
from weighted_descent import initial_forms,show

p=19
a,b,c,d,e,f,w,z=S.symbols('a b c d e f w z')
def expr(mask,X):
    ks=[k for k in range(10,19) if mask>>(k-10)&1];assert len(ks)+1==len(X)
    delta=6 if mask==71 else 5
    _,Q=initial_forms(mask,{k:i for i,k in enumerate(ks)},[1]*len(X),delta,9)
    return sum(n*S.prod(u**i for u,i in zip(X,k)) for k,n in show(Q,9).items())
def gb(eq,*X):
    return list(S.groebner(eq,*X,modulus=p,order='grevlex'))
def check71():
    Q=expr(71,(a,b,c,d,w));F=Q-w**9
    # If the observed C root is outer, use C as the unit normalization.
    U=Q.subs(c,1);K=S.Symbol('K');U=U+(K-1)*w**9
    k=-pow(9,-1,p)*S.diff(U-K*w**9,w).subs(w,1)
    U=U.subs(K,k)
    assert gb([U.subs(w,1),a*U.subs(w,a),b*U.subs(w,b)],a,b)==[1]
    # At the half-depth, C is nonzero and H1 admits a constant contribution.
    eq=[a*F.subs(w,a),b*F.subs(w,b),F.subs(w,c),1-2*(b-c)**2,1-z*c]
    G=S.groebner(eq,z,a,b,c,modulus=p)
    assert list(G)==list(S.groebner([-3*c+z,a-c,b+6*c,c*c+6],z,a,b,c,modulus=p))
    for u in (a,b,c):assert gb([*G,S.diff(F,w).subs(w,u)],z,a,b,c)==[1]
    print('71: outer C simplicity and inner half-depth cluster',flush=True)
def check111():
    Q=expr(111,(a,b,c,d,e,f,w))-w**9
    # Inner D != 0: normalise D=1 to establish D simplicity and ratios.
    U=Q.subs(d,1)
    h=[U.subs(w,1)]+[u*U.subs(w,u) for u in (a,b,c)]
    assert gb(h+[S.diff(U,w).subs(w,1)],a,b,c)==[1]
    assert gb(h,a,b,c)==gb([a-1,b-1,c-8],a,b,c)
    out=S.Poly(U.subs({a:1,b:1,c:8}),w,modulus=p)
    assert out.gcd(out.diff()).degree()==0
    assert sorted(n for n in range(19) if not out.eval(n)%19)==[1,2,3,8]
    # Inner D = 0: choose the first nonzero A,B,C as the scale.
    U=Q.subs(d,0)
    for bits in product([0,1],repeat=3):
        T=[v for v,j in zip((a,b,c),bits) if j]
        if not T:continue
        Z={v:0 for v,j in zip((a,b,c),bits) if not j}|{T[0]:1}
        V=U.subs(Z);R=[V.subs(w,1),*[V.subs(w,v) for v in T[1:]]]
        if len(T)==1:
            assert int(R[0])%p
        elif len(T)==2:
            assert gb(R,*T[1:])==[1]
        else:
            assert gb(R,*T[1:])==gb([b-c,c*c-7*c-3],b,c)
    for C,R in [(12,[1,9,12,16]),(14,[1,6,14,17])]:
        V=S.Poly(U.subs({a:1,b:C,c:C}),w,modulus=p)
        assert V.gcd(V.diff()).degree()==0
        assert ordered_roots(V)==R
        assert all(V.eval(x)%19 for x in (6*C,-6*C))
    print('111: all inner quartic residue configurations',flush=True)
def ordered_roots(P):
    return [i for i in range(19) if not P.eval(i)%19]
if __name__=='__main__':
    check71();check111()

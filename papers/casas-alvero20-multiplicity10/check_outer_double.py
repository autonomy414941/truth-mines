"""Recover the unique possible repeated outer residue point of mask 111."""
import sympy as S
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from check_outer_111 import a,b,c,w,K,U,V,p,gd,cv,ev

kk=-pow(9,-1,p)*U.diff(w).subs(w,1)
W=U+kk*w**9
P=W-W.subs(w,1)

def check_zero_support():
    j=S.Symbol('j')
    for Z,T in (({b:0,c:0},()),({b:0},(c,)),({c:0},(b,))):
        F=[S.expand((W.subs(w,1)+V).subs(Z)),
           S.expand((a*P.subs(w,a)).subs(Z)),
           S.expand(1-j*kk.subs(Z)*S.prod(T))]
        F.extend(S.expand(P.subs(w,x).subs(Z)) for x in T)
        assert list(S.groebner(F,a,*T,j,modulus=p,order='grevlex'))==[1]

def check_both():
    F=S.Poly(S.expand(P.subs(w,b)),b,c,modulus=p)
    G=S.Poly(S.expand(P.subs(w,c)),b,c,modulus=p)
    R=S.Poly(S.resultant(F.as_expr(),G.as_expr(),b),c,modulus=p)
    assert R.degree()==118
    found=[]
    def check(B,C,E,fd,bd):
        K0=ev(kk,B,C,E)[0]
        if not B or not C or not K0:return
        q=gd(ev(W.subs(w,1)+V,B,C,E),ev(a*P.subs(w,a),B,C,E),E)
        if len(q)>1:
            assert fd==bd==1 and len(q)==2
            found.append(tuple(int(str(v))%19 for v in (-q[0],B,C,K0)))
    for f,_ in R.factor_list()[1]:
        if f.eval(0)%19==0:continue
        E=MonogenicFiniteExtension(f.monic());C=E.convert(c)
        d=gd(cv(F.as_expr(),b,E),cv(G.as_expr(),b,E),E)
        while len(d)>1 and not d[0]:d=d[1:]
        if len(d)==2:
            check(-d[0],C,E,f.degree(),1);continue
        assert f.degree()==1 and f.eval(1)%19==0 and len(d)==13
        L=S.Poly(F.as_expr().subs(c,1),b,modulus=p)
        J=S.Poly(G.as_expr().subs(c,1),b,modulus=p)
        for g,_ in L.gcd(J).factor_list()[1]:
            if not g.eval(0)%19:continue
            E=MonogenicFiniteExtension(g.monic())
            check(E.convert(b),E.one,E,1,g.degree())
    assert found==[(3,3,12,7)]
    A,B,C,K0=found[0]
    Q=S.Poly((W+V).subs({a:A,b:B,c:C}),w,modulus=p)
    fac=Q.factor_list()[1]
    assert sorted((g.degree(),n) for g,n in fac)==[(1,1),(1,1),(1,2),(5,1)]
    assert Q.gcd(Q.diff()).monic()==S.Poly(w-1,w,modulus=p)
    print('111: unique repeated outer residue (A,B,C,K)=(3,3,12,7)',flush=True)
if __name__=='__main__':
    check_zero_support();check_both()

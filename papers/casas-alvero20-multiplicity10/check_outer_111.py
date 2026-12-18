"""Automated initial residue elimination in mask 111, simple external case."""
import sympy as S
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from weighted_descent import initial_forms, show
from padic_lift import Ring
p=19
a,b,c,d,e,w,K=S.symbols('a b c d e w K')
X=(a,b,c,d,e,w)
def expression(terms):
    return sum(v*S.prod(x**i for i,x in zip(key,X)) for key,v in terms.items())
h,q=initial_forms(111,{10:0,11:1,12:2,13:3,15:4,16:3},[1]*6,5,10)
Q=expression(show(q,9)).subs({d:1})+(K-1)*w**9
H=expression(show(h,7)).subs({d:1})
assert S.Poly(H-7*(2*(c-1)**2+(e-1)**2),e,c,modulus=p).is_zero
V=Q.subs(w,0);U=Q-K*w**9-V
D=c**9-1;N=U.subs(w,1)-U.subs(w,c)
P=D*(U-U.subs(w,1))+N*(w**9-1)
def gd(a,b,F):
    def trim(z):
        while z and not z[-1]:z.pop()
    trim(a);trim(b)
    while b:
        while len(a)>=len(b):
            u=a[-1]/b[-1];d=len(a)-len(b)
            for j,v in enumerate(b):a[j+d]-=u*v
            trim(a)
        a,b=b,a
    return [x/a[-1] for x in a] if a else []
def cv(F,w,E):
    R=S.Poly(F,w)
    return [E.convert(R.nth(i)) for i in range(R.degree()+1)] if not R.is_zero else []
def ev(F,B,C,E,n=21):
    out=[E.zero]*n
    for (r,s,t),v in S.Poly(F,a,b,c,modulus=p).terms():out[r]+=E.convert(v)*B**s*C**t
    return out
def back(K,B,C,E):
    N0=ev(U.subs(w,1)+V,B,C,E)
    P0=ev(a*(U-U.subs(w,1)).subs(w,a),B,C,E)
    N0[0]+=K;P0[10]+=K;P0[1]-=K
    return gd(N0,P0,E)
def strip(R,S0):
    while True:
        g=R.gcd(S0)
        if g.degree()<=0:return R
        R=R.exquo(g)
def usual():
    found=[]
    for j in (6,-6):
        es=1+j*(c-1)
        F=S.Poly(b*P.subs(w,b),b,c,modulus=p);G=S.Poly(es*P.subs(w,es),b,c,modulus=p)
        R=strip(S.Poly(S.resultant(F.as_expr(),G.as_expr(),b),c,modulus=p),S.Poly(c*D,c,modulus=p))
        assert R.degree()==(72 if j==6 else 75)
        for g,_ in R.factor_list()[1]:
            E=MonogenicFiniteExtension(g.monic());C=E.convert(c)
            d=gd(cv(F.as_expr(),b,E),cv(G.as_expr(),b,E),E)
            while len(d)>1 and not d[0]:d=d[1:]
            assert len(d)<=2
            if len(d)!=2:continue
            B=-d[0];K0=ev(N,B,C,E)[0]/ev(D,B,C,E)[0]
            if not K0:continue
            q=back(K0,B,C,E)
            if len(q)>1:
                assert len(q)==2 and g.degree()==1
                found.append(tuple(int(str(v))%19 for v in (-q[0],B,C,E.convert(es),K0)))
        R0=strip(S.Poly((es*P.subs(w,es)).subs(b,0),c,modulus=p),S.Poly(c*D,c,modulus=p))
        for g,_ in R0.factor_list()[1]:
            E=MonogenicFiniteExtension(g.monic());C=E.convert(c);B=E.zero
            K0=ev(N,B,C,E)[0]/ev(D,B,C,E)[0]
            if K0:
                gg=back(K0,B,C,E)
                if len(gg)>1:
                    assert g.degree()==1 and len(gg)==2
                    found.append(tuple(int(str(v))%19 for v in (-gg[0],B,E.convert(ee),K0)))
    assert sorted(found)==[(0,14,2,14,7),(1,3,3,8,2)]
    print('111 usual cases:',sorted(found),flush=True)
def zero_c():
    found=[]
    U0=U.subs(c,0);Y=U0-U0.subs(w,1)
    for ee in (7,14):
        if ee==7:
            rb=S.Poly(Y.subs(w,ee),b,modulus=p)
        else:
            kb=S.Poly(Y.subs(w,ee),b,modulus=p).mul_ground(-pow((pow(ee,9,p)-1)%p,-1,p)).as_expr()
            rb=S.Poly(b*(Y.subs(w,b)+kb*(b**9-1)),b,modulus=p)
        for g,_ in rb.factor_list()[1]:
            E=MonogenicFiniteExtension(g.monic());B=E.convert(b);C=E.zero
            if ee==7:
                q0=ev(Y.subs(w,b),B,C,E)[0]
                q1=B**9-E.one
                if not q1:
                    assert q0
                    continue
                K0=-q0/q1
            else:K0=ev(kb,B,C,E)[0]
            if K0:
                gg=back(K0,B,C,E)
                if len(gg)>1:
                    assert g.degree()==1 and len(gg)==2
                    found.append(tuple(int(str(v))%19 for v in (-gg[0],B,E.convert(ee),K0)))
    assert found==[(0,14,14,7)]
    q=S.Poly(Q.subs({a:0,b:14,c:0,K:7}),w,modulus=19)
    assert q.gcd(q.diff()).degree()==0
    ans=Ring(5,7).reject(111,{10:0,11:1,12:0,13:2,15:1,16:2},[1]*3,[(0,),(14,),(1,)],[7,9,9,9],1)
    assert ans==(1,(13,))
    print('111 C=0: one residue point, rejected at first digit',flush=True)
def crops():
    for cc in sorted({i*i%19 for i in range(1,10)}-{1}):
        F=S.Poly((U.subs(w,cc)-U.subs(w,1)).subs(c,cc),b,modulus=p)
        assert F.degree()==3
        for g,_ in F.factor_list()[1]:
            E=MonogenicFiniteExtension(g.monic());B=E.convert(b);C=E.convert(cc);one=E.one
            def Ef(t):return E.convert(13)*t**4+E.convert(8)*t**3+(10*C+14*C*C)*t*t+(13*B*C+3*B*C*C+3*B*B+18*B**3)*t
            for j in (6,-6):
                es=E.convert(1+j*(cc-1));f=[];bad=False
                for t in (B,es):
                    if not t:continue
                    d=t**9-one;n=Ef(one)-Ef(t)
                    if d:f.append(n/d)
                    elif n:bad=True
                if bad:continue
                assert f
                if f[0] and all(v==f[0] for v in f):assert len(back(f[0],B,C,E))==1
    print('111 C^9=1 but C!=1: no points',flush=True)
if __name__=='__main__':
    usual();zero_c();crops()

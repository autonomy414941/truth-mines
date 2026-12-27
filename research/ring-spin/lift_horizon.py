"""Bifurcation four-metric and dual of the pullback of lifted H."""
from stationary_lift import *
def geometry(label,g,C0,pt):
    gp=simp(g.extract([0,1,3,4],[0,1,3,4]).subs(pt))
    C=simp(C0[3:5,0].subs(pt))
    W=F(1+gp[0,0])
    b=gp[2:,0]
    H=gp[2:,2:]
    X=simp(H.inv()*b)
    eq(X.diff(x))
    eq(gp[0,0]-b.dot(X))
    c2=F(gp[1,1]*H.det())
    D=s.sqrt(F(c2*(x+2)**4))/(x+2)**2 if label!='MP' else s.sqrt(c2)
    # use the positive density in these charts
    if D.subs(x,Q(1,3))<0: D=-D
    eq(D**2-c2)
    c=F(-C[1].diff(x)/X[0]/D)
    eq(s.cancel(C[0].diff(x)-X[1]*c*D))
    a=simp(b/W)
    U=simp(M([a[1].diff(x),-a[0].diff(x)])/D)
    P=simp(U.col_join(M([c/W-C.dot(U)])))
    eta=C.col_join(M([1]))
    gamma=simp(s.diag(W*H-(1+W)*b*b.T/W,0)+eta*eta.T/W)
    eq(W*gp[1,1]*gamma.det()-D**2)
    Xh=X.col_join(M([-C.dot(X)]))
    eq(Xh.diff(x).applyfunc(s.cancel))
    for sign in [1,-1]:
        K=Xh+M([0,0,sign])
        eq(K.dot(gamma*K)-1)
    V=F(P.dot(gamma*P))
    jp=F(P.diff(x).dot(gamma*P.diff(x))/(2*W*gp[1,1]))
    form=simp(gamma*P)
    # differential and twist of the dual one-form
    print(label,"volume density",D,"H^2",V,"H dual Killing",jp==0,"parallel",jp==0 and form.diff(x)==s.zeros(3,1))
    print("Killing defect square, sample",s.N(jp.subs(x,Q(1,3)),12),"d(c/W^2)=0?",F((c/W**2).diff(x))==0)
    return V,jp

if __name__=="__main__":
    (label,mp,C,_),(_,ps,P,_)=tests()
    V,jp=geometry(label,mp,C,{y:4})
    eq(V-Q(2,5));eq(jp)
    V,jp=geometry("ER",ps,P,{y:-2,l:Q(1,2),n:0})
    eq(V+3*(x-2)/16);eq(jp)
    V,jp=geometry("PS",ps,P,{y:-2,l:Q(13,18),n:Q(1,9)})
    eq(V-Q(3,26)*(340*x**3+1048*x**2+1251*x+1530)/(2*x+9)**3)
    assert jp.subs(x,Q(1,3))>Q(1,10)

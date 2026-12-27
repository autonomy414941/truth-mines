"""Two-spin spherical control for the two moments, sign as in end_mp.py."""
import sympy as s
from spin_moment import q,S,F,topmoment

def mp(a,b,A=2,B=1,m=10):
    t=S(0,1)
    # BL squared radius a/t, sin^2 theta q+q(1-q)*b
    y=q+q*(1-q)*b
    sigma=(a+t*(A*A*(1-y)+B*B*y)).norm()
    delta=((a+t*A*A)*(a+t*B*B)-m*t*a).norm()
    M=(m/sigma).norm()
    bs=[(M*A*y/q).norm(),(M*B*(1-y)/(1-q)).norm()]
    R=((a+t*A*A)*y/q+t**2*M*A**2*y**2/q).norm()
    T=((a+t*B*B)*(1-y)/(1-q)+t**2*M*B**2*(1-y)**2/(1-q)).norm()
    H=(t**2*M*A*B*y*(1-y)/(q*(1-q))).norm()
    def radial(i,j):
        return ((a.L(i)+2*a)*(a.L(j)+2*a)*sigma/delta+
                (y.L(i)+y)*(y.L(j)+y)*sigma/(y*(1-y))).norm()
    return [R,T,radial(1,1)-R/q,radial(0,0)-T/(1-q),radial(0,1),H],M,bs

def solve(metric,kmax=3):
    aa,bb=[1],[0]
    for k in range(1,kmax+1):
        S.order=k
        z=s.symbols(f"z:{2*k+1}")
        d1,d2=map(lambda zs:sum(v*q**i for i,v in enumerate(zs)),[z[:k+1],z[k+1:]])
        hh,W,bs=metric(S(*aa,d1),S(*bb,d2))
        eqs=[]
        for i,h in enumerate(hh):
            for (j,),v in s.Poly(s.cancel(h[k]),q).terms():
                if j>=k-(i>=2):eqs.append(v)
        sol=s.linsolve(eqs,z)
        print("k",k,"solution",sol,flush=True)
        assert sol!=s.EmptySet
        sub=dict(zip(z,next(iter(sol))))
        extra=dict.fromkeys(z,0)
        aa.append(F(d1.subs(sub).subs(extra)))
        bb.append(F(d2.subs(sub).subs(extra)))
    a,b=S(*aa),S(*bb)
    hh,W,bs=metric(a,b)
    print('map',a,b)
    for i,h in enumerate(hh):
        print('h',i,h)
    print('W/t',W,'beta/t',bs,flush=True)
    return a,b,hh,W,bs

if __name__=='__main__':
    out=topmoment(solve(mp))
    assert not any(out.values())

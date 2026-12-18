"""Second ramified boundary: rebuild and verify the finite initial/digit ideals."""
import sympy as S
from weighted_descent import initial_forms

p=19
A,t,x,y,W,K=S.symbols('A t x y W K')
XX=(A,t,x,y,W)
base=(12*t+3)*(t**9+2*t-3)-2*(t*t+3*t-4)

def expr(R,w):
    return sum(c*K**(1-v)*S.prod(z**i for z,i in zip(XX,key))
               for (u,v,key),c in R.items() if u==w)

def run(mask):
    ks=[k for k in range(10,19) if mask>>(k-10)&1]
    h,q=initial_forms(mask,{k:i for i,k in enumerate(ks)},[1]*5,7,10)
    H0,H1=(expr(h,u) for u in (8,9));Q0,Q1=(expr(q,u) for u in (9,10))
    beta=int(Q0.coeff(W,2))
    K0=-10*beta*(12*t+3)
    def spec(v):return S.expand(v.subs({K:K0,A:1},simultaneous=True))
    P=spec(Q0)
    # At the first two witnesses, the derivatives include the evaluation variable.
    J=S.Matrix([Q0.subs(W,A),Q0.subs(W,t)]).jacobian([A,t])
    J=J.applyfunc(spec);det=J.det()
    assert S.Poly(det,t,modulus=19).gcd(S.Poly(base,t,modulus=19)).degree()==0
    errors=S.Matrix([spec(Q1.subs(W,A)),spec(Q1.subs(W,t))])
    N=-J.adjugate()*errors
    if mask==99:
        for sub in ({x:S.Integer(0),y:t},{y:t}):
            G=S.groebner([base,spec(H1).subs(sub,simultaneous=True)]+
                         ([x] if x in sub else [P.subs(W,x)]),x,t,modulus=19)
            expected=[1] if x in sub else list(S.groebner([x-1,base],x,t,modulus=19))
            assert list(G)==expected
    else:
        for sub in ({x:S.Integer(0),y:-9*t*pow(14,-1,19)},
                    {y:S.Integer(0),x:-9*t*pow(15,-1,19)},
                    {y:-(9*t+15*x)*pow(14,-1,19)}):
            active=[u for u in (x,y) if sub.get(u,u)!=0]
            used=set().union(*(sub.get(u,u).free_symbols for u in active))
            T=sorted(used-{t},key=str)+[t]
            def subst(u):return S.expand(u.subs(sub,simultaneous=True))
            G=S.groebner([base,*[subst(P.subs(W,u)) for u in active]],*T,modulus=19)
            if len(sub)==2:
                assert list(G)==[1];continue
            def red(u):return G.reduce(subst(u))[1]
            D=[red(P.diff(W).subs(W,u)) for u in active]
            N0,N1=map(red,N)
            F=red((det*spec(H1)+int(H0.coeff(t))*N1)*S.prod(D))
            for j,u in enumerate(active):
                num=red(-det*spec(Q1).subs(W,u)-spec(Q0.diff(A)).subs(W,u)*N0
                        -spec(Q0.diff(t)).subs(W,u)*N1)
                F=red(F+int(H0.coeff(u))*num*S.prod(D[:j]+D[j+1:]))
            R=S.groebner([*G,F],*T,modulus=19)
            assert list(R)==list(S.groebner([x-1,t-1],*T,modulus=19)),list(R)
    print(mask,'PASS: regenerated boundary leading and correction terms',flush=True)

if __name__=='__main__':
    run(99);run(275)

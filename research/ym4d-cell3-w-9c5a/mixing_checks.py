"""Reproduce the Fourier reduction, the sign test and real-space checks."""
from itertools import combinations, permutations
import numpy as np
import sympy as S
from scipy.integrate import quad
from scipy.special import ive
from odd_kernel import D, Green, curl, vface, magnetic, response, L, B, triple


def symbolic():
    z = S.symbols("a b c d")
    a,b,c,_ = z
    s = S.symbols("s")
    u = [0,-(1/c-1)/s,(1/b-1)/s,0]
    v = [(1/c-1)/s,0,-(1/a-1)/s,0]

    def bar(f):
        return S.sympify(f).xreplace({t:1/t for t in z})

    def X(f):
        return -a*S.diff(f,a)+(a-1/a)*S.diff(f,s)

    def curl2(f,i):
        return (z[i]-1)*f[1]-(b-1)*f[i]

    def mixed(f,i):
        return X(2*b*f[i]-(z[i]-1)*f[1])+((1+b)*f[i]+f[1] if i==0 else 0)

    t = 0
    for i in [0,2,3]:
        r1 = -int(i==2)-curl2(u,i)
        r2 = -curl2(v,i)
        t += bar(r1)*mixed(v,i)-bar(r2)*mixed(u,i)
    w = -bar(a*u[1])*(1+b)*v[0]+bar(u[1])*(1-b)*v[0]

    # Average powers of exp(iq) by the cosine recurrence. Clear s first.
    x = S.symbols("x:4")
    num = S.expand(4*s**3*(t-w))
    def even_monomial(term):
        pd = term.as_powers_dict()
        f = term
        for zi,xi in zip(z,x):
            k = pd.get(zi,0)
            f = f/zi**k*S.chebyshevt(abs(k),1-xi/2)
        return f
    num = S.expand(sum(map(even_monomial,num.as_ordered_terms())))
    assert not set(z).intersection(num.free_symbols)
    sym = sum(num.xreplace(dict(zip(x,p))) for p in permutations(x))/24
    ss,e2,e3,e4 = [sum(S.prod(q) for q in combinations(x,j)) for j in range(1,5)]
    simplified = (-2*ss**2 - 4*ss*e2/3 + ss*e3/12 + e2**2/3 + 2*e3 + 2*e4/3)
    assert S.expand(sym.subs(s,ss)-simplified)==0
    assert simplified.subs({q:4 for q in x})>0
    assert simplified.subs(dict(zip(x,[4,0,0,0])))<0

    # Four exact torus integration-by-parts identities with common s^3.
    def ibp(numerators,h):
        return S.expand(sum(((2-q)*y+q*(4-q)*S.diff(y,q))*ss**(3-h)
                            -h*q*(4-q)*y*ss**(2-h)
                            for q,y in zip(x,numerators)))
    a1 = ibp([1]*4,1)
    a2 = ibp([e2]*4,2)
    a3 = ibp([S.diff(e3,q) for q in x],2)
    a4 = ibp([S.diff(e2,q) for q in x],1)
    assert S.expand(a1-(4*ss**2-2*e2*ss))==0
    assert S.expand(a2-(8*e2*ss+3*e3*ss-4*e2**2))==0
    assert S.expand(a3-(4*e2*ss-e3*ss-24*e3-8*e4))==0
    assert S.expand(a4-(6*ss**3-e2*ss**2-8*e2*ss-3*e3*ss))==0
    target = ss**3/8-ss**2-e2*ss**2/48
    assert S.expand(simplified/4-target-a1/8+(a2+a3+a4)/48)==0
    print("sign average, permutation average, IBP and sign-changing corners passed")


def heat():
    # y=t/(1+t) maps the infinite interval to [0,1].
    def integrand(y,m):
        t = y/(1-y)
        f,h = ive(0,2*t),ive(1,2*t)
        return f**(4-2*m)*(f-h)**(2*m)/(1-y)**2
    values = [quad(integrand,0,1,args=(m,),epsabs=2e-13,epsrel=2e-13)[0]
              for m in range(2)]
    z0,z1 = values
    result = .125-z0-z1/2
    print("Z0 Z1 M",z0,z1,result)
    assert -.084 < result < -.083
    return result


def numeric():
    rng = np.random.default_rng(43)
    x,y = rng.normal(size=(2,4)+(4,)*4)
    f = rng.normal(size=(6,)+(4,)*4)
    assert abs(np.sum(B(x,y)*f)-np.sum(L(x,f)*y))<2e-10
    value = heat()
    err = 1
    for n in [6,8,12,16,24]:
        M,tau,r,J = response(n)
        if n==8:
            # A single output component at time 2 by direct trilinear form.
            t0 = triple(n,[2,0,0]).sum()
            assert abs(t0-tau[0,0,0,0,2])<1e-14
            # Divergence does not force zero mean on a finite torus.
            assert np.linalg.norm(J.sum(axis=(1,2,3,4)))>1e-5
        diff = abs(M[0,1]-value)
        assert diff<err
        err = diff
        t = n//3
        p = (slice(None),0,0,0,t)
        quotient = (r[p]@tau[p])/(r[p]@r[p])
        print("n, first moment, time, transport quotient",n,M[0,1],t,quotient)
    assert err<.0005 and abs(quotient-value)<.005
    # Numerical check of a gradient sign against the x-space response.
    G,_ = Green(10)
    v = vface(G,*magnetic[0])
    assert abs(curl(v)[0,0,0,0,0]-.5*(1-10**-4))<1e-14
    print("scaled time-axis ratio",np.sqrt(6)*np.pi*value)


if __name__=="__main__":
    symbolic()
    numeric()

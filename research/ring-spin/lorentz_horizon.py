"""Test full Lorentzian spin matrices against intrinsic horizon limits.

The generator X_A = partial_A + b beta_A T has an invariant angular spin
frame along each torus on the punctured collar. The determinant of the
additive bracket of the two spin generators is independent of that frame.
"""
from stationary_metrics import mp, examples, two_forms, advanced, d_pair
from horizontal_loops import gamma
from screen_determinants import samples, horizon_det, Q

eta=mp.diag([-1,1,1,1,1])
gam=[gamma[0]*gamma[1]*gamma[2]*gamma[3]]+gamma


def comm(a,b):
    return a*b-b*a


def operators(metric,u,r):
    g=metric(u,r)
    f=-g[0,0]
    h,beta=g[1:,1:],g[1:,0]
    X=mp.inverse(h)*beta
    lapse=mp.sqrt(f+mp.fdot(beta,X))
    E=mp.zeros(5)
    E[0,0]=1/lapse
    E[1:,0]=-X/lapse
    E[1:,1:]=mp.inverse(mp.cholesky(h).T)
    assert mp.norm(E.T*g*E-eta)<mp.mpf('1e-60')
    dh=[mp.zeros(5)]+[d_pair(metric,u,r,i) for i in range(2)]+[mp.zeros(5)]*2
    omega=mp.zeros(5)
    omega[1:,1:]=two_forms(metric,u,r)[1]
    b=2/(1+f*f)
    result=[]
    for a in (3,4):
        Y=mp.eye(5)[:,a]+b*beta[a-1]*mp.eye(5)[:,0]
        d=mp.matrix(5,5)
        for j in range(5):
            d[:,j]=dh[j]*Y
        m=E.T*(d-d.T)*E/2
        lift=eta*m*eta
        C=-sum(lift[j,k]*gam[j]*gam[k] for j in range(5) for k in range(5))/4
        for k in range(5):
            assert mp.norm(comm(C,gam[k])-sum((eta*m)[j,k]*gam[j]
                for j in range(5)))<mp.mpf('1e-60')
        t=eta*(Y.T*omega*E).T
        corr=sum(t[j]*gam[j] for j in range(5))
        result.append((C,corr))
    return result


def tests(ops):
    ans=[]
    for c in (0,mp.mpf(1)/4):
        A,B=[C+c*F for C,F in ops]
        K=comm(A,B)
        det=mp.det(K)
        assert abs(mp.im(det))<mp.mpf('1e-56')
        ans.append(mp.re(det))
    return ans


if __name__=='__main__':
    mp.dps=115
    peak=0
    for (name,data,far),(other,g,primitive,point) in zip(examples(),samples()):
        assert name==other
        coeff=horizon_det(g,primitive,point)
        target=[mp.mpf(str((coeff[0]+coeff[1]*c**2)**2)) for c in (0,Q(1,4))]
        seed,_,h,e,u=data
        print(name,'screen',mp.nstr(target,12),flush=True)
        last=mp.inf
        for eps in ('1e-5','1e-9','1e-13'):
            pairs=[]
            for sign in (1,-1):
                ops=operators(advanced(data),u,h+sign*mp.mpf(eps))
                pairs.append(tests(ops))
            err=max(abs(v-w)/(1+abs(w)) for side in pairs for v,w in zip(side,target))
            print('  ',eps,mp.nstr(pairs,11),'scaled error',mp.nstr(err,7),flush=True)
            assert err<last/1000
            last=err
        peak=max(peak,last)
        assert last<mp.mpf('1e-8')
        for region,lat,rad in [('end',*map(mp.mpf,far)),('ergop',u,e+mp.mpf('1e-8')),
                              ('ergom',u,e-mp.mpf('1e-8'))]:
            vals=tests(operators(seed,lat,rad))
            assert min(abs(v) for v in vals)>mp.mpf('1e-17')
            print('  ',region,mp.nstr(vals,10),flush=True)
    print('maximum final scaled discrepancy',mp.nstr(peak,10))

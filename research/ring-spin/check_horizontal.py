"""Cross-check exact angular determinants, closed loop precision and flat control."""
from horizontal_loops import operators, additive_gap, mp, examples, advanced
from infinitesimal_test import angular, cases, obstruction, Q


def comm(A, B):
    return A*B-B*A


def direct_det(pair, c):
    A, B = [LC+c*t for LC,t in pair]
    K = comm(A,B)
    return mp.det(comm(K,comm(A,K)))


def samples(precision):
    with mp.workdps(precision):
        ans = []
        for name,data,far in examples():
            metric,_,h,e,u = data
            for seed,lat,r in [(metric, *map(mp.mpf, far)),
                               (metric, u, e+mp.mpf('1e-8')),
                               (metric, u, e-mp.mpf('1e-8')),
                               (advanced(data), u+mp.mpf('0.1'), h+mp.mpf('1e-7')),
                               (advanced(data), u+mp.mpf('0.1'), h-mp.mpf('1e-7'))]:
                op = operators(seed,lat,r)
                ans.extend(additive_gap(op,c) for c in [0,mp.mpf(1)/4])
        return ans


def flat(u,r):
    return mp.diag([-1,1,1,u**2,r**2])


if __name__ == '__main__':
    mp.dps = 85
    P = operators(flat,mp.mpf('1.7'),mp.mpf('3.5'))
    assert abs(direct_det(P,0)) < mp.mpf('1e-65')
    assert additive_gap(P,mp.mpf(1)/4) < mp.mpf('1e-65')
    print('flat polar control passed',flush=True)
    peak = mp.mpf(0)
    for (name,g,point),(other,data,far) in zip(cases(),examples()):
        assert name==other
        for cyl in (False,True):
            P = operators(data[0],*map(mp.mpf,far),cylinder=cyl)
            op,_,_,_ = angular(g,point,cyl)
            for c in (0, Q(1,4)):
                exact = mp.mpf(str(obstruction(op,c).evalf(80)))
                test = direct_det(P,mp.mpf(str(c)))
                peak=max(peak,abs(test/exact-1))
        print(name,'angular determinants checked',flush=True)
    print('peak relative error, 16 exact determinants',mp.nstr(peak,8),flush=True)
    assert peak<mp.mpf('1e-45')
    a,b = samples(63),samples(85)
    diff = max(abs(x/y-1) for x,y in zip(a,b))
    print('peak relative change in',len(a),'singular values',mp.nstr(diff,8))
    assert min(a)>mp.mpf('1e-10') and diff<mp.mpf('1e-21')

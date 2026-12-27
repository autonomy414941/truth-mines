"""Probe the stationary limit and both sides of the outer horizon."""
from stationary_metrics import mp, examples, advanced, horizontal, signature_data, two_forms


def cylinder(g):
    return (1+g[0,0])*g[1:,1:]-g[1:,0]*g[1:,0].T


def test_case(name, data, far):
    seed, _, horizon, ergo, origin = data
    print(name)
    a, r = map(mp.mpf, far)
    assert -seed(a,r)[0,0] > 0
    # The original circular gauge degenerates at the horizon. Near the
    # stationary limit only the orthogonal time connection has a pole.
    last = None
    for delta in ('1e-4','1e-7','1e-10'):
        pair = []
        for sign in (1,-1):
            rad = ergo+sign*mp.mpf(delta)
            g = seed(origin,rad)
            f, om, raw, reg, residual = two_forms(seed,origin,rad)
            assert f*sign>0 and mp.norm(residual)<mp.mpf('1e-49')
            assert min(mp.eigsy(M,eigvals_only=True)[0]
                       for M in [horizontal(g),cylinder(g)])>0
            assert mp.norm(raw)>mp.mpf('0.1')
            pair.append((mp.norm(raw)/f**2,mp.norm(reg),mp.norm(om)))
        print('  stationary limit',delta,mp.nstr(pair[0],9))
        if last:
            assert mp.mpf('0.98') < pair[0][0]/(10**6*last[0]) < mp.mpf('1.02')
        last = pair[0]
    assert max(abs(u-v) for u,v in zip(pair[0][1:],pair[1][1:]))<mp.mpf('1e-6')

    collar = advanced(data)
    least = mp.inf
    for side in (1,-1):
        for i in range(-8,9):
            # Avoid coordinate axes. The analytic identities on the axes
            # are checked in symmetric_chart.py.
            u = origin + mp.mpf(i)/(20 if name=='MP' else 10)
            g = collar(u,horizon+side*mp.mpf('1e-8'))
            low, lowh, invtime, det = signature_data(g)
            lowc = mp.eigsy(cylinder(g),eigvals_only=True)[0]
            least = min(least,low,lowh,lowc)
            assert invtime>1 and det<0 and least>0, (u,invtime,det,least)
    print('  least sampled spatial eigenvalue',mp.nstr(least,10))
    values=[]
    u = origin+mp.mpf('0.1')
    for eps in ('1e-5','1e-8'):
        limits = []
        for sign in (1,-1):
            r = horizon+sign*mp.mpf(eps)
            g = collar(u,r)
            f,om,raw,reg,res = two_forms(collar,u,r)
            assert mp.norm(res)<mp.mpf('1e-40')
            limits.append([mp.norm(g),mp.norm(om),mp.norm(reg)])
        jump = max(abs(u-v)/(1+abs(u)+abs(v)) for u,v in zip(*limits))
        print('  horizon',eps,'norms from exterior',mp.nstr(limits[0],10),
              'relative two-sided difference',mp.nstr(jump,8))
        values.append(jump)
    assert values[1]<values[0]/500 and values[1]<mp.mpf('1e-4')


if __name__=='__main__':
    for parameters in examples():
        test_case(*parameters)

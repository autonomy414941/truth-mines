"""Probe the nested changes of time and the comparison paths in window.tex."""
import numpy as np

def stagger():
    # At a fixed output time, determine how much deeper time changes
    # can move the input to a switch, using normalized dyadic times.
    rng = np.random.default_rng(60361)
    a = np.arange(0., 1., 1/20000)+1/40000
    nlevels = 340
    for case in range(5):
        bits = rng.integers(0, 2, size=nlevels)
        if case == 0:
            bits[:] = np.arange(nlevels)%2
        x, y = .2, .2
        last = np.full_like(a, -1, dtype=int)
        for n in range(nlevels-1, -1, -1):
            w = .012*2.**(-n/32)
            c = (5+a)/8
            x = (x+bits[n])/2
            y = (y+bits[n])/2
            if bits[n]:
                err = abs(y-x)
                assert np.max(err) <= 4*w
                active = abs(y-c) <= w
                assert np.all(abs(x-c[active]) <= 5*w)
                assert np.mean(active) <= 80*w+2/len(a)
                last = np.where(active & (last<0), n, last)
                y = .5+(y-.5-np.clip(y-c+w, 0., 2*w))/(1-4*w)
                assert np.all((y >= .5-1e-12) & (y <= 1+1e-12))
        print("nested switches", case, "deepest sampled", np.max(last),
              "mean cost envelope", format(np.mean(1.01**(1+last)), '.5g'))


L, H, lam, amp = .015, 1.e-4, .007, .014
R = np.sqrt(L*H)


def velocity(v, x):
    # Flat optical gauge. The first coordinate moves, the second is passive.
    return amp*lam*np.sin(v*H/lam**2)*np.cos(x/lam)


def ref(v, s, x):
    y = x
    for _ in range(6):
        y = x-L*s*velocity(v, y)
    return y


def flow(v, s, t, x):
    y = ref(v, s, x)
    return y+L*t*velocity(v, y)


def position(t, p, a, depth):
    # A piecewise linear retiming with a constant switch interval.
    tree = []
    x = t
    for n in range(depth-1, -1, -1):
        width = 2.**(-n)
        left = np.minimum(np.floor(t/width)*width, 1-width)
        mid = left+width/2
        right = t>=mid
        c = (5+a)/8
        w = .012*2.**(-n/32)
        y = (x-left)/width
        y0 = .5+(y-.5-np.clip(y-c+w, 0., 2*w))/(1-4*w)
        z = np.where(right,left+width*y0,x)
        assert np.max(abs(z-x)) < 3*width*w
        rho = np.clip((y-c+w)/(2*w), 0., 1.)
        tree.append((left, mid, left+width, right, rho))
        x = z
    y = .22*R*p*x+.1*lam
    for left, mid, end, right, rho in reversed(tree):
        z0 = flow(left, left, mid, y)
        z1 = flow(mid, end, mid, flow(left, left, end, y))
        y = np.where(right,(1-rho)*z0+rho*z1,y)
    base = np.minimum(np.floor(t*2**depth),2**depth-1)/2**depth
    return flow(base, base, t, y)


def check():
    rng = np.random.default_rng(61771)
    for n in [1, 4, 8, 12]:
        t = np.linspace(0, 1, 4001)
        a = rng.uniform(size=t.size)
        p = rng.uniform(-1, 1, size=t.size)
        x = position(t, p, a, n)
        y = flow(0, 0, t, .22*R*p*t+.1*lam)
        assert np.max(abs(x[[0,-1]]-y[[0,-1]])) < 1.e-12
        ts = t[1:-1]
        ds = 1.e-9
        dx = (position(ts+ds, p[1:-1], a[1:-1], n)
              -position(ts-ds, p[1:-1], a[1:-1], n))/(2*ds)
        rate = np.abs(dx-L*velocity(ts, ref(ts, ts, x[1:-1])))/R
        assert np.max(rate) < np.sqrt(2*(1-amp))
        length = max(sum(abs(np.diff(position(np.full_like(t,time), 2*t-1, t, n))))
                     for time in [.004, .36, .611, .7333, .918, .995])/R
        assert length < 2.
        print(f"depth={n:2d}, normalized speeds up to {max(rate):.5g}, "
              f"sampled normalized lengths up to {length:.5g}")


if __name__ == "__main__":
    stagger()
    check()

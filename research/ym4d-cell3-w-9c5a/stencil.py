"""Numerical tests of the nonlinear SU(2) centered path average.

Unit quaternions, periodic positive links, uniform average of ordered shortest
paths at each end independently, all 81 shifts. No gauge fixing or reweighting.
"""
import itertools

import numpy as np

D = range(4)
OFFSETS = sorted(itertools.product((-1, 0, 1), repeat=4), key=lambda z: sum(map(abs, z)))
E = np.eye(4, dtype=int)
ONE = np.array([1., 0., 0., 0.])


def check(test, description):
    if not test:
        raise ArithmeticError(description)


def qmul(a, b):
    w, x, y, z = np.moveaxis(a, -1, 0)
    s, t, u, v = np.moveaxis(b, -1, 0)
    return np.stack((w*s-x*t-y*u-z*v, w*t+x*s+y*v-z*u,
                     w*u+y*s+z*t-x*v, w*v+z*s+x*u-y*t), axis=-1)


def adj(a):
    return a * np.array([1., -1., -1., -1.])


def norm(a):
    return np.linalg.norm(a, axis=-1, keepdims=True)


def unit(a):
    # Choose the identity at a zero mean. The classical noise cost there is zero.
    return np.divide(a, norm(a), out=np.broadcast_to(ONE, a.shape).copy(), where=norm(a) > 0)


def expq(vec):
    r = norm(vec)
    return np.concatenate([np.cos(r), vec * np.sinc(r/np.pi)], axis=-1)


def link(u, mu):
    return u[..., mu, :]


def fresh(L):
    return np.broadcast_to(ONE, (L,)*4+(4, 4)).copy()


def move(a, mu, d=1):
    return np.roll(a, -d, axis=mu)


def path_product(a, b, c, d):
    return qmul(qmul(a, b), qmul(c, d))


def energy(u):
    val = 0.
    for mu, nu in itertools.combinations(D, 2):
        a, b = link(u, mu), link(u, nu)
        p = path_product(a, move(b, mu), adj(move(a, nu)), adj(b))
        val += 0.5 * np.square(p-ONE).sum()
    return val


def gauge(u, g):
    return np.stack([qmul(qmul(g, link(u, mu)), adj(move(g, mu))) for mu in D], axis=-2)


def reflection(u, k):
    v = np.take(u, (-np.arange(u.shape[k])) % u.shape[k], axis=k)
    v[..., k, :] = adj(move(link(v, k), k, 1))
    return v


def section(v):
    # The section for the one-sided stencil, used here to test its failure.
    l = v.shape[0]
    u = fresh(2*l)
    for a in itertools.product((0, 1), repeat=4):
        for mu in D:
            if a[mu]:
                u[tuple(slice(i, None, 2) for i in a)+(mu,)] = link(v, mu)
    return u


def sample(u, z, mu):
    idx = tuple((np.arange(0, u.shape[k], 2)+z[k]) % u.shape[k] for k in D)
    return link(u[np.ix_(*idx)], mu)


def average(u, centered=True):
    sh = tuple(n//2 for n in u.shape[:4])
    a = {}
    out = np.zeros(sh+(4, 4))
    for z in OFFSETS:
        if min(z) < 0 and not centered:
            continue
        d = sum(map(abs, z))
        if not d:
            a[z] = np.broadcast_to(ONE, sh+(4,))
        else:
            az = np.zeros(sh+(4,))
            for j in D:
                if z[j]:
                    pred = tuple(z-z[j]*E[j])
                    edge = sample(u, pred, j) if z[j] > 0 else adj(sample(u, z, j))
                    az += qmul(a[pred], edge) / d
            a[z] = az
        weight = 2.**(-4-d) if centered else 1./16
        for mu in D:
            out[..., mu, :] += weight * path_product(
                a[z], sample(u, z, mu), sample(u, z+E[mu], mu), adj(move(a[z], mu)))
    return out


def noise_cost(m, v):
    return float((0.5 * norm(m) * np.square(v-unit(m))).sum())


def literal(u, mu):
    # Independently sum the two connector path lists at one origin.
    def get(start, seq):
        x, a = np.array(start, dtype=int), ONE
        for axis, sign in seq:
            if sign < 0:
                x[axis] -= 1
            b = u[tuple(x % u.shape[0])+(axis,)]
            a = qmul(a, b if sign > 0 else adj(b))
            if sign > 0:
                x[axis] += 1
        return a
    result = np.zeros(4)
    count = 0
    for z in OFFSETS:
        terms = list(itertools.permutations([(i, z[i]) for i in D if z[i]]))
        x = [get((0,)*4, seq) for seq in terms]
        y = [adj(get(2*E[mu], seq)) for seq in terms]
        line = get(z, [(mu, 1), (mu, 1)])
        result += 2.**(-4-sum(map(abs, z))) * np.mean(
            qmul(qmul(np.asarray(x)[:, None], line), np.asarray(y)[None, :]), axis=(0, 1))
        count += len(x)*len(y)
    return result, count


def main():
    rng = np.random.default_rng(9105)
    v = fresh(4)
    theta = 0.05
    v[0, 0, 0, 0, 0] = expq(np.array([theta, 0., 0.]))
    u = section(v)
    old, m = average(u, False), average(u)
    check(np.max(abs(old-v)) < 1.e-13, 'one-sided section')
    # Root link at X=0 is attenuated by a negative transverse shift in the plane.
    print('section at one small kink, angle', theta)
    print('M[0,0] =', m[0, 0, 0, 0, 0], 'old defect', np.max(abs(old-v)))
    print('centered maximum error, noise cost', np.max(abs(m-v)), noise_cost(m, v))
    check(np.max(abs(m-v)) > theta/5, 'centered section must fail')
    hit = (0, 0, 0, 0, 0)
    check(np.max(abs(m[hit] - (525*ONE+499*v[hit])/1024)) < 2.e-14, 'exact kink')
    # Every gauge-invariant version replacing M by its direction also fails.
    check(np.max(abs(unit(m)[hit] - v[hit])) > theta/5, 'kink direction')
    u = expq(.22*rng.normal(size=(8,)*4+(4, 3)))
    g = unit(rng.normal(size=(8,)*4+(4,)))
    m = average(u)
    a, count = literal(u, 2)
    err = [np.max(abs(m[0, 0, 0, 0, 2]-a)),
           np.max(abs(average(gauge(u, g))-gauge(m, g[::2, ::2, ::2, ::2])))]
    err += [np.max(abs(average(reflection(u, k))-reflection(m, k))) for k in D]
    print('paths per link', count, 'literal, gauge and four reflection errors', [float(t) for t in err])
    check(max(err) < 5.e-14, 'equivariance or literal paths')
    # Independent checks of plane-wave linearization and coherence in all four directions.
    L = 16
    idx = np.indices((L,)*4)
    f = np.cos(2*np.pi*idx[1]/L)
    for kind in ('smooth', 'rough', 'center', 'spike', 'aligned', 'squeezed'):
        u = fresh(L)
        if kind in ('smooth', 'aligned', 'squeezed'):
            u[..., 2, :] = expq(.01*f[..., None]*np.array([1., 0., 0.]))
        elif kind == 'rough':
            u = expq(.3*rng.normal(size=(L,)*4+(4, 3)))
        elif kind == 'center':
            u *= rng.choice([-1., 1.], size=u.shape[:-1]+(1,), p=[.04, .96])
        else:
            u[0, 0, 0, 0, 2] = -ONE
        initial = energy(u)
        noise = 0.
        history = []
        for stage in range(3):
            m = average(u)
            v = unit(m)
            if kind == 'smooth' and stage == 0:
                expected = 2*.01*np.cos(np.pi/L)**2*f[::2, ::2, ::2, ::2]
                check(np.max(abs(np.arctan2(v[..., 2, 1], v[..., 2, 0])-expected))
                      < 1.e-7, 'plane-wave attenuation')
            if kind in ('aligned', 'squeezed'):
                v = qmul(v, expq((.5 if kind == 'aligned' else -.5)*v[..., 1:]))
            noise += noise_cost(m, v)
            u = v
            history.append(round(float(energy(u)/(initial+noise)), 9))
        print(kind, 'terminal action / accumulated unweighted cost', history)
        check(max(history) < 4., 'diagnostic range, not a universal bound')


if __name__ == '__main__':
    main()

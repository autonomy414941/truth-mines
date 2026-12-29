"""Point-index, flux, topology and plane-wave checks for calibrated-collapse.md."""
from fractions import Fraction as F
from math import cos, cosh, exp, log, sin, sinh, sqrt


def det(m):
    a, b, c = m
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) + a[1]*(b[2]*c[0]-b[0]*c[2])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))


def flat_and_flux():
    cases = 0
    for k in (1, 2, 3):
        for i in range(1, 32):
            length = F(i, 8)
            for j in range(1, 21):
                s = length*j/21
                # Flat J in the three examples, expressed in remaining time.
                area = (s/length)**k
                integral = area*s/(k+1)
                assert 4*integral >= area*s
                assert (4*integral == area*s) == (k == 3)
                for b in range(1, 9):
                    r = s*b/8
                    t = length-r
                    diag = [r/length]*k+[F(1)]*(3-k)
                    gap = [F(0)]*k+[1/length]*(3-k)
                    for d, c in zip(diag, gap):
                        assert d/t == c + 1/t-1/length
                    assert (r/length)**k * (1-s/length)**3 <= area
                    cases += 1
    return cases


def noncommuting_shape():
    """R=diag(1,-1,0), non-diagonal initial shape, lifetime one."""
    count = 0
    for k in (1, 2, 3):
        c = [[float(k <= 2)+float(k == 1)*i*j for i in range(3)] for j in range(3)]
        point_end = [sin(1), sinh(1), 1.]
        ratio0 = [cos(1)/point_end[0], cosh(1)/point_end[1], 1.]
        scaled = []
        for n in range(1, 17):
            r = 2.**(-n)
            t = 1-r
            a = [sin(t), sinh(t), t]
            da = [cos(t), cosh(t), 1.]
            q = [1., -1., 0.]
            # The remaining integral of 1/A_i^2.
            gap = [da[i]/a[i]-ratio0[i] for i in range(3)]
            assert min(gap) > 0
            b0 = [[c[i][j]-ratio0[i]*(i == j) for j in range(3)] for i in range(3)]
            shape = [[da[i]*(i == j)+a[i]*b0[i][j] for j in range(3)] for i in range(3)]
            rate = [[-q[i]*a[i]*(i == j)+da[i]*b0[i][j] for j in range(3)] for i in range(3)]
            for i in range(3):
                for j in range(3):
                    assert abs(shape[i][j]/a[i]-c[i][j]-gap[i]*(i == j)) < 2e-14
                    assert abs(a[i]*rate[i][j]-da[i]*shape[i][j]+(i == j)) < 2e-14
                    count += 1
            jac = det(shape)
            assert jac > 0
            scaled.append(jac/r**k)
        assert abs(scaled[-1]/scaled[-2]-1) < 0.0002
    return count


def torus():
    """Check finite uniform targets for dense irrational winding."""
    count = 0
    for m in (1, 2):
        a = [sqrt(2), sqrt(3)][:m]
        bins = 14
        targets = {}
        for n in range(6000):
            bucket = tuple(int(((n*x) % 1)*bins) for x in a)
            targets.setdefault(bucket, n)
            if len(targets) == bins**m:
                break
        assert len(targets) == bins**m
        # T'=exp(-d) with the product T'cosh(chi) evaluated stably.
        d = n+16.
        for winding in targets.values():
            chi = winding+1.
            time_cost = exp(-d+chi)+exp(-d-chi)
            assert 1-time_cost-m/bins**2-0.25 > 0
            count += 1
    return count


def wave():
    """A direct integration of the two small Riccati coefficients on the log scale."""
    count = 0
    for c in (0.03, 0.05, 0.06):
        z, h = 0., 0.1
        y = (0., 0., 0.)
        def rhs(s, u):
            q = c/sqrt(1+s)
            a, b, _ = u
            return -a+a*a+q, -b+b*b-q, -a-b
        def step(k, f):
            return tuple(u+h*v*f for u, v in zip(y, k))
        offsets = []
        for i in range(1, 20001):
            k1 = rhs(z, y)
            k2 = rhs(z+h/2, step(k1, 0.5))
            k3 = rhs(z+h/2, step(k2, 0.5))
            k4 = rhs(z+h, step(k3, 1))
            y = step(tuple(a+2*b+2*d+e for a, b, d, e in zip(k1, k2, k3, k4)), 1/6)
            z += h
            a, b, logdet = y
            assert 0 < a < 0.25 and -0.25 < b < 0 and a+b > 0 and logdet < 0
            count += 1
            if i in (10000, 20000):
                offsets.append(logdet+2*c*c*log(1+z))
                assert abs((1+z)*(a+b)/(2*c*c)-1) < 0.0022
        assert abs(offsets[-1]-offsets[0]) < 1e-5
    return count


if __name__ == "__main__":
    total = sum(test() for test in (flat_and_flux, noncommuting_shape, torus, wave))
    print(f"{total} calibrated collapse cases passed")

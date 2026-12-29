"""Exact model checks for spacetime-certificates.md. No evolution theorem."""
from fractions import Fraction as F
from itertools import product


def round_crossings():
    cases = 0
    # Flat metric -lapse^2 dt^2 + dx^2, nonconcentric round regions.
    # displacement d of centers. c is displacement dotted with the unit ray.
    for ref in range(1, 5):
        for outer in range(ref + 1, 12):
            for d in range(outer - ref):
                for k in range(-9, 10):
                    c = F(d * k, 9)

                    def offset2(lam):
                        return d*d + 2*c*(outer-lam) + (outer-lam)**2

                    def arrival(lam):
                        return (ref + lam)**2 - offset2(lam)

                    s = (outer**2 + 2*outer*c + d**2 - ref**2) / (2*(outer + ref + c))
                    assert 0 < s < outer
                    assert arrival(s) == 0
                    assert outer-s == ((outer + ref)**2 - d**2) / (2*(outer + ref + c))
                    for eps in (F(1, 97), s / 2, (outer - s) / 3):
                        assert arrival(s - eps) < 0 < arrival(s + eps)
                    for lapse in (F(1, 3), F(1), F(13, 7)):
                        coord = s / lapse
                        assert (lapse*coord)**2 == s**2
                        assert arrival(lapse*coord) == 0
                        # The initial complement first reaches each inward ray
                        # non-chronologically up to the center, strictly past it.
                        for lam in (s, (s+outer)/2, F(outer), F(outer)+F(1, 9)):
                            gap = lam - max(0, outer - abs(outer-lam))
                            assert (gap == 0) == (lam <= outer)
                            assert (gap > 0) == (lam > outer)
                        cases += 1
    return cases


def escape_mesh():
    count = 0
    # Comparison only. The unbounded lapse here is not a vacuum solution.
    # Radial path x=M/(1-M*t) reaches every L in the same finite time band.
    for m in range(1, 4):
        for ell in range(m+1, m+13):
            duration = F(1, m) - F(1, ell)
            assert 0 < duration < m
            c = 2 + ell**2
            h = 1 + 4*ell*(1 + ell**2)
            s = 2*m*c
            error = h*(2*m+s)*(s*s + 4*m*m)
            for power in range(8):
                steps = 1 << power
                mesh = F(1, steps)
                path = [1/(F(1, m) - i*duration*mesh) for i in range(steps+1)]
                assert path[0] == m and path[-1] == ell
                for x, y in zip(path, path[1:]):
                    v = (y-x)/mesh
                    assert v == duration*x*y
                    assert v <= s
                    assert v*v <= duration**2*(1+x*x)**2 + error*mesh
                    for sign_h, sign_q in product((-1, 1), repeat=2):
                        ph = 1 + sign_h * mesh/2
                        pq = (1+x*x)**2 + sign_q * mesh/2
                        enlarged = error + s*s + 4*m*m
                        assert ph*v*v <= duration**2*pq + enlarged*mesh
                        count += 1

    # Constant flat coefficients. A coarse relaxation permits a fake path
    # from radius 1 to 4 in coordinate time 2. A fine mesh excludes every
    # path, by the triangle inequality and the uniform speed bound.
    m, ell, c, h = 1, 4, 2, 1
    s = 2*m*c
    error = h*(2*m+s)*(s*s+4*m*m) + s*s+4*m*m
    assert (ell-m)**2 <= (2*m)**2 + error
    assert (ell-m)**2 > (2*m)**2 + F(error, 128)
    return count


def branches():
    # A single point at arbitrary resolution recovers equality.
    count = 0
    for i, j in product(range(-12, 13), repeat=2):
        x, y = F(i, 7), F(j, 7)
        for k in (0, 1, 7, 13, 14, 27, 100):
            eps = F(1, k+1)
            shared = max(abs(x-(x+y)/2), abs(y-(x+y)/2)) < eps
            assert shared == (abs(x-y) < 2*eps)
            if k >= 13:
                assert shared == (x == y)
            count += 1
    # At every finite stage O_j=(j,infinity) for j<=n has a witness.
    # After one bounded neighborhood is fixed there is an impossible move.
    for n in range(100):
        center = F(2*n+1, 2)
        radius = F(1, 8)
        assert all(center-radius > j for j in range(n+1))
        assert center+radius < n+1
        count += 1
    return count


if __name__ == "__main__":
    a, b, c = round_crossings(), escape_mesh(), branches()
    print(f"Passed {a} crossing, {b} relaxed mesh, {c} precision and coherence cases")

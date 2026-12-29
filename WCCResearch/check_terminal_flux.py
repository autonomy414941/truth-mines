"""Scalar and Jacobian tests for terminal-flux.md. No numerical GR solver."""
from fractions import Fraction as F
from math import log, sinh


def flat_cap():
    count = 0
    for height in (F(1, 3), F(1), F(5, 2), F(16)):
        for k in range(1, 100):
            s = height*k/100
            tau = height-s
            r = (height**2-tau**2)/(2*height)
            t = height-r
            assert t**2-r**2 == tau**2 and r < s
            hyperbolic_sine = r/tau
            assert abs(hyperbolic_sine-sinh(log(height/tau))) < 1.e-12
            # Radial contraction identity for the null flux.
            assert tau**3*hyperbolic_sine**2/tau == r*r
            # Integrate the flux density in tau and in its deficit.
            primitive = lambda x: (height**4*x-2*height**2*x**3/3+x**5/5)/(4*height**2)
            flux = primitive(height)-primitive(tau)
            assert flux == s**3/3-s**4/(4*height)+s**5/(20*height**2)
            assert 0 < flux < s**3/3
            # The maximal arrival from a free initial foot beats tau.
            assert t-tau == r*r/(t+tau)
            if k <= 50:
                assert hyperbolic_sine**2 <= 8*s/height
            count += 1
    return count


def round_barrier():
    count = 0
    for i in range(1, 31):
        r0 = F(i, 13)
        for j in range(1, 41):
            length = F(j, 10)*r0
            edge_j = 2/r0+2/length
            assert (edge_j > 6/length) == (length > 2*r0)
            for k in range(1, 20):
                d = r0*k/20
                radius = r0-d
                speed_sq = 1+4*d/length
                # Multiply J and the full test threshold by W to stay rational.
                weighted_j = 2/radius+2/(length*speed_sq)
                if length >= 2*r0:
                    assert r0*r0-radius*radius < length*d
                    assert weighted_j > 6/length
                # Isotropic flat null Jacobi tensor from the sphere.
                jarea = (1-d/r0)**2
                theta = -2/radius
                assert 2*d/(r0*r0)-2/r0 == theta*jarea
                assert -2/(radius*radius) == -theta**2/2
                assert d*d == jarea*(d*r0/radius)**2  # point/section distinction
                count += 1
    return count


def powers():
    count = 0
    for i in range(1, 50):
        alpha = F(i, 100)
        dyadic_sum_ratio = 2**float(alpha-F(1, 2))
        assert 0 < dyadic_sum_ratio < 1
        for k in range(1, 21):
            z = F(1, 2**k)
            # A constant area cannot satisfy the polar bound at all scales.
            assert z*z > z**3
            # A square-root area is consistent with both the averaged power
            # and the strict subcritical exponents. This tests only (5).
            assert z**.5 < z**float(alpha)
            count += 1
    return count


if __name__ == "__main__":
    print("flat polar cap and flux", flat_cap())
    print("round barrier and area", round_barrier())
    print("dyadic powers", powers())

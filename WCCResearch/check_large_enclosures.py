"""Exact scalar tests for large-enclosures.md and enclosure-clock.md."""
from fractions import Fraction as F
from math import sqrt


def cuts():
    count = 0
    for s in (5, 8, 19, 100, 10001):
        for b in (1, 2, 3):
            for h in (0, F(1, 3), F(2, 3), F(9999, 10000)):
                c = h*(s-b)
                assert c+b < s
                k = s+b
                numer = k*k-c*c
                r0 = (k+c)/2
                assert 2*r0-b == s+c
                # At the top the remaining time is half the nearest gap plus b/2.
                assert s-r0+b == (s-c+b)/2
                for j in range(-30, 31):
                    x = F(j, 30)  # cos(theta)
                    d = k-c*x
                    r = numer/(2*d)
                    g_slope = (1-x*x)*c*c/(d*d)   # |grad log r|^2
                    lap_log_r = g_slope-2*x*c/d
                    lap_q_G = 2*(lap_log_r+g_slope)/r
                    E = 1+g_slope
                    theta_k = lap_q_G-2/r-4*g_slope/(2*r)
                    assert theta_k == 2*(lap_log_r-1)/r
                    assert theta_k/E == -2/(s+b-r)
                    assert b < r <= r0
                    assert 0 < s-r+b <= s
                    # Unit energy on the old slice is E times the coefficient of L.
                    assert 1/E == F(1, 2)*(1+(r-c*x)/(s+b-r))
                    count += 1
    return count


def reciprocal():
    # Time scaled by D. In the first regime the plus sign gives a gap.
    # In the second, the minus sign on a shorter seam gives the opposite gap.
    count = 0
    for n in (8, 32, 256):
        j = F(1, n)
        short = j/32
        for power in range(-20, 21):
            y = j*F(2)**power
            for z in (0, F(1, 2), 1, 5, 10**6):
                for ratio in (F(3, 4), 1, F(5, 4)):
                    if y <= j/4:
                        q = F(2, 9)
                        beta = q/2+ratio*j*z
                        assert beta >= q/2 and y*z <= beta/2
                        assert (sqrt(beta)-sqrt(y*z))**2 >= float(q)/32
                    else:
                        beta = -short+ratio*short*z
                        if beta < 0:
                            continue
                        assert z >= F(1, 2) and beta <= y*z/4
                        assert (sqrt(y*z)-sqrt(beta))**2 >= float(j)/40
                    count += 1
        # A single additive gap would not give the needed uniform fraction.
        for z in (10**3, 10**6):
            y = j
            assert (y*z-j)/(y*z) > F(9, 10)
    return count


def jacobians():
    count = 0
    for ell in range(1, 18):
        for i in range(1, 14):
            kappa = F(i, 9)
            for n in range(2, 19):
                D = n**4
                j = n**3
                q_star = ell*kappa/D
                assert kappa/D * (ell/q_star) == 1
                assert F(D, j)*F(j, 32*D) == F(1, 32)
                assert D**.6/j < 1
                # Absorption by truncating the square at unit deficit.
                eps = F(1, n)
                z = F(1, ell)
                hessian_test = 2*kappa**2 - 2*z*eps*(1+kappa**2)
                assert hessian_test >= -2*eps
                count += 1
    return count


def nonexhausting():
    # In flat space let the nearest radius remain fixed as the ball grows.
    for n in range(4, 150):
        s = n**3
        c = s-4
        b = 2
        rmax = (s+b+c)/2
        assert s-(rmax-b) == 3
        # At physical distance of order one the height drop has a strictly
        # positive limit. The tilt becomes small only for exhausting balls.
        x = 1-1/(2*(s+c)**2)
        r = ((s+b)**2-c*c)/(2*(s+b-c*x))
        assert 2*(rmax-r) > .03
        # The same computation with c=s/2 gives a drop tending to zero.
        c = s/2
        x = 1-1/(2*(s+c)**2)
        drop = (s+b+c)*c*(1-x)/(s+b-c*x)
        assert 0 < drop < 1/s
    return 146


if __name__ == "__main__":
    print("round moving cuts", cuts())
    print("fixed depth ratio", reciprocal())
    print("incidence and scalar absorption", jacobians())
    print("nonexhausting flat tests", nonexhausting())

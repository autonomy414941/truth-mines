"""Directed rational bounds for the scalar onset criterion."""
from fractions import Fraction
from math import isqrt
import sys
from check import natural_log_interval, SCALE


GRID = 1 << 14
LOG2_LO, LOG2_HI = natural_log_interval(Fraction(2))


def ln2_div_up(x):
    ratio = SCALE * x / LOG2_LO
    return -(-ratio.numerator // ratio.denominator)


def log_bounds(m):
    k = m.bit_length() - 1
    lo, hi = natural_log_interval(Fraction(m, 1 << k))
    lo = SCALE * (k + lo / LOG2_HI)
    hi = SCALE * (k + hi / LOG2_LO)
    return (lo.numerator // lo.denominator, -(-hi.numerator // hi.denominator))


def main():
    logs = [(0, 0)] + [log_bounds(m) for m in range(1, 2*GRID+1)]
    fact_lo, fact_hi = [0], [0]
    for m in range(1, 4096):
        a, b = logs[m]
        fact_lo.append(fact_lo[-1]+a)
        fact_hi.append(fact_hi[-1]+b)
    point = "--point-max" in sys.argv
    tested = 0
    failures = []
    for n in range(157, 4096):
        N = n-1
        binom = 1
        tail = 0
        for j in range(n//2+1):
            if j:
                binom = binom*(n-j+1)//j
            tail += binom
            if j > N//2:
                break
            if 2*(n-j)*binom >= 4*(1 << n):
                break
            if j <= n//16:
                if 8*tail > 3*(1 << n) or (point and j and binom < (1 << (4*j+1))):
                    raise ValueError("near-endpoint density premise")
                continue
            tested += 1
            if 8*tail > 3*(1 << n):
                failures.append((n,j,'density'))
                continue
            D = n-2*j
            if D < 2:
                raise ValueError("tail denominator premise")
            log_choose_lo = fact_lo[n]-fact_hi[j]-fact_hi[n-j]
            tail_corr = 2*(n*SCALE-log_choose_lo
                           +ln2_div_up(Fraction(1))+logs[D][1]-SCALE)
            if (N-2*j)**2 >= N:
                den = N*(N-1)
                num = den-4*j*(N-j)
                z = isqrt(GRID*GRID*num//den)
                u_log_lo = logs[GRID+z][0] - GRID.bit_length()*SCALE
                L_hi = SCALE-u_log_lo
            else:
                L_hi = 2*SCALE
            if n*((L_hi-3*SCALE)*D + tail_corr) + (2*SCALE*D if point else 0) > 0:
                failures.append((n,j,'entropy'))
    if failures:
        raise ValueError(f"{len(failures)} failed criteria; last={failures[-1]}")
    print(f"{tested:,} tail criteria verified, n=157..4095")


if __name__ == "__main__":
    main()

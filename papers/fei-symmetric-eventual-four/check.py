"""Rigorous entropy upper checks for all symmetric signs through n=12."""
from fractions import Fraction
from math import comb
import sys


SCALE = 1 << 24


def natural_log_interval(u):
    z = (u - 1) / (u + 1)
    lower = 2 * sum((z ** (2*i + 1) / (2*i + 1) for i in range(14)),
                    Fraction(0))
    remainder = 2 * z**29 / (29 * (1-z*z))
    return lower, lower + remainder


LOG2_LO, LOG2_HI = natural_log_interval(Fraction(2))


def log2_lower_scaled(m):
    k = m.bit_length() - 1
    ln_hi = natural_log_interval(Fraction(m, 1 << k))[0]
    scaled = (k + ln_hi / LOG2_HI) * SCALE
    return scaled.numerator // scaled.denominator


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def main():
    logs = [0] + [log2_lower_scaled(m) for m in range(1, 4097)]
    point = "--point-max" in sys.argv
    total = 0
    for n in range(1, 13):
        N = 1 << n
        weights = [comb(n, k) for k in range(n+1)]
        table = [[sum((-1)**t * choose(k, t) * choose(n-k, j-t)
                      for t in range(k+1))
                  for k in range(n+1)] for j in range(n+1)]
        values = [N] + [0]*n
        if point and n>=2:
            z=N-2
            k=z.bit_length()-1
            _,ln_hi=natural_log_interval(Fraction(z,1<<k))
            scaled=(k+ln_hi/LOG2_LO)*SCALE
            up=-(-scaled.numerator//scaled.denominator)
            point_lower=z*z*(2*n*SCALE-2*up)+(N-1)*4*(2*n-2)*SCALE
        prev = 0
        for code in range(1, 1 << n):
            mask = code ^ (code >> 1)
            changed = mask ^ prev
            prev = mask
            j = changed.bit_length()
            step = -2 if mask & changed else 2
            for k in range(n+1):
                values[k] += step * table[j][k]
            if point and mask in ((1 << (n-1)),N-1):
                continue
            influence_num = sum(2*(n-j)*weights[j] for j in range(n)
                                if ((mask << 1) ^ mask) & (1 << j))
            entropy_upper = sum(
                weights[k]*v*v*(2*n*SCALE - 2*logs[abs(v)])
                for k, v in enumerate(values) if v
            )
            bad = (entropy_upper*(2*n)>=point_lower*influence_num
                   if point else entropy_upper>4*influence_num*N*SCALE)
            if bad:
                raise ValueError(f"bound not verified at n={n}, mask={mask}")
            total += 1
    print(f"{total:,} nonconstant symmetric signs verified up to global sign")


if __name__ == "__main__":
    main()

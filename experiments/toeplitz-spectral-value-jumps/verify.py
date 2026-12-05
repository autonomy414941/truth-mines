"""Exact controls for the cubic half-line Toeplitz example. Run with python3 -E -B -O."""

from fractions import Fraction as F
from math import comb
from functools import cache


def check(condition, description):
    if not condition:
        raise ArithmeticError(description)


def multiply(left, right):
    out = [F(0)] * (len(left) + len(right) - 1)
    for j, x in enumerate(left):
        for k, y in enumerate(right):
            out[j + k] += x * y
    return out


def add(left, right):
    out = list(left) + [F(0)] * max(0, len(right) - len(left))
    for k, value in enumerate(right):
        out[k] += value
    return out


shift, x, h = F(11, 10), F(1, 4), F(1, 2)
offset = x - shift
symbol = multiply([shift, 1], add(multiply([shift, 1], [shift, 1]), [F(1, 16)]))
slope = [k * symbol[k] for k in range(1, 4)]
# Along z = offset + it the real and imaginary parts are polynomials in t.
real = [sum(symbol[j] * comb(j, k) * offset ** (j-k) for j in range(k, 4))
        * (-1) ** (k // 2) for k in (0, 2)]
imag = [sum(symbol[j] * comb(j, k) * offset ** (j-k) for j in range(k, 4))
        * (-1) ** (k // 2) for k in (1, 3)]
check(real == [F(1, 32), F(-3, 4)], "real part on the segment")
check(imag == [F(1, 4), -1], "imaginary part t(h-t)(h+t)")
check(real[0] + h*h*real[1] == F(-5, 32), "shared negative real endpoint")
check(imag[0] + h*h*imag[1] == 0 and imag[0] > 0, "positive ray crossing is upward")
check(offset**2 + h*h == F(389, 400) < F(99, 100)**2, "compact point evaluations")
check((shift - 1)**3 == F(1, 1000) < real[0], "root separation and gap")
check(3*(x*x+h*h) + F(1, 16) == 1, "bound for the derivative")


@cache
def endpoint_power(n):
    if n == 0:
        return (F(1), F(0))
    a, b = endpoint_power(n-1)
    return (offset*a - h*b, h*a + offset*b)


@cache
def moment(n):
    # pi times the channel applied to z**n, by evaluating a polynomial primitive.
    return sum(c * endpoint_power(n+j+1)[1] / (n+j+1) for j, c in enumerate(slope))


check(moment(0) == 0 and moment(1) == F(-1, 16), "orthogonal directions and nonzero channel")
poly = [F(1)]
for k in range(13):
    check(sum(c*moment(j) for j, c in enumerate(poly)) == 0,
          f"closed-path primitive for a^{k}")
    poly = multiply(poly, symbol)

# Compute the transfer at zero without integrating around the image loop.
# Coefficients of 1/a are bounded by binom(n+2,2) / shift**(n+3).
# For |z| <= .99 and the segment of length 1, |pi ell(z**n)| <= .99**n / 2.
limit = 300
coefficients = [1/symbol[0]]
for n in range(1, limit+1):
    coefficients.append(-sum(symbol[k]*coefficients[n-k]
                             for k in range(1, min(3, n)+1))/symbol[0])
partial = sum(c*moment(n) for n, c in enumerate(coefficients))
n = limit+1
q = F(99, 100)/shift
ratio = q * F(n+3, n+1)
check(ratio < 1, "geometric tail ratio")
tail = F(comb(n+2, 2), 2) * q**n / (shift**3 * (1-ratio))


def atan_bounds(v):
    s = sum((-1)**j * v**(2*j+1)/(2*j+1) for j in range(16))
    return s, s + v**33/33


a_lo, a_hi = atan_bounds(F(1, 5))
b_lo, b_hi = atan_bounds(F(1, 239))
pi_lo, pi_hi = 16*a_lo - 4*b_hi, 16*a_hi - 4*b_lo
check(tail < F(1, 10**8), "tail accuracy")
check(partial-tail <= pi_hi and pi_lo <= partial+tail, "Machin interval intersects replay")
check(F(99999999, 10**8) < (partial-tail)/pi_hi <= (partial+tail)/pi_lo
      < F(100000001, 10**8), "transfer is within 1e-8 of one")
check(-(partial-tail)/pi_hi < 0, "reversing the segment reverses the transfer")

# At lambda=10 the ray misses the loop, and the point is in the resolvent.
exterior = 10
check((1+shift)**3 + (1+shift)/16 < exterior, "exterior point is off the spectrum")
check(real[0] < exterior and real[1] < 0, "exterior point has zero winding")
for radius, open_fills, closed_fills in (
        (F(99, 100), False, False), (F(1), False, True), (F(101, 100), True, True)):
    gain = F(-1)
    check(1 + gain == 0 and (abs(gain) < radius) == open_fills, "open gain ball")
    check((abs(gain) <= radius) == closed_fills, "closed gain ball")
print("PASS: cubic path, 13 closed primitives, 301-term rational resolvent replay, "
      "Machin enclosure and negative controls")

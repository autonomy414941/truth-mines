"""Check the exact finite arithmetic used by the paired-spectrum example."""

from math import isqrt

p = 277
assert all(p % d for d in range(2, isqrt(p) + 1))
f = lambda t: t**4 - 5*t**2 + 3
roots = [t for t in range(p) if f(t) % p == 0]
assert roots == [32, 56, 221, 245]
assert [pow((t-4) % p, (p-1)//2, p) for t in roots] == [1, 1, p-1, 1]
ram = 179
assert all(ram % d for d in range(2, isqrt(ram) + 1))
assert f(4) == ram and (4*4**3 - 10*4) % ram != 0
# Discriminant of x^4 + b*x^2 + d is 16*d*(b^2-4*d)^2.
assert (16*3*(25-12)**2) % ram != 0
print("Verified primes 179 and 277, inertia witness, and the single residual sign flip.")

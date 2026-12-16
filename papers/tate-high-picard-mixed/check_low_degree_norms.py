"""Exact finite check of the integer-norm obstruction in the accompanying note."""

from itertools import permutations
from math import isqrt, prod


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def cubic(x):
    return x**3 - x**2 - 3*x + 1


def norm(a, b, c):
    matrix = [[a, -c, -b-c], [b, a+3*c, 3*b+2*c], [c, b+c, a+b+4*c]]
    return sum(
        (-1)**sum(s[i] > s[j] for i in range(3) for j in range(i+1, 3))
        * prod(matrix[i][s[i]] for i in range(3))
        for s in permutations(range(3))
    )


def main():
    denom = 1000
    intervals = [(-1482, -1481), (311, 312), (2170, 2171)]
    scale = denom**2
    limit = 78

    def scaled_cubic(u):
        return u**3 - denom*u**2 - 3*scale*u + denom**3

    require(all(scaled_cubic(l)*scaled_cubic(u) < 0 for l, u in intervals),
            "The three intervals must isolate the cubic roots")
    require(all(4*max(abs(l), abs(u)) < 9*denom for l, u in intervals),
            "The absolute root bound failed")
    require(all(4*(intervals[i+1][0]-intervals[i][1]) > 7*denom for i in range(2)),
            "The root separation bound failed")
    n = norm(3911, -124, 1)
    require(n == 4*67*881*245033, "The reference norm failed")
    for p, x in [(67, 62), (881, 582)]:
        require(all(p % d for d in range(2, isqrt(p)+1)), "Not prime")
        require(cubic(x) % p == 0 and (3*x*x-2*x-3) % p != 0, "Bad branch")
        require(((x-62)**2+67) % p == 0 and n % (p*p) != 0, "Wrong valuation")
        require(pow((x-12) % p, (p-1)//2, p) == p-1, "Branch must be nonsplit")

    modulus = 67*881
    crt_inverse = pow(67, -1, 881)
    for b in range(-5*limit, 5*limit+1):
        for c in range(-limit, limit+1):
            a67 = (-62*b-62**2*c) % 67
            a881 = (-582*b-582**2*c) % 881
            a = (a67+67*((a881-a67)*crt_inverse % 881)) % modulus
            if 2*a > modulus:
                a -= modulus
            if abs(a) > 5*limit:
                continue
            for l, u in intervals:
                low = a*scale + min(b*l, b*u)*denom + min(c*l*l, c*u*u)
                high = a*scale + max(b*l, b*u)*denom + max(c*l*l, c*u*u)
                if high <= 0 or low > limit*scale:
                    break
            else:
                raise SystemExit(f"Unexpected candidate: {(a, b, c)}")
    print("PASS: no positive-conjugate candidate with all conjugates at most 78")


if __name__ == "__main__":
    main()

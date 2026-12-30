"""Independent cyclic series checks for bounded degrees and divided differences."""

from functools import lru_cache
from math import comb, factorial

from propagation import valuation


@lru_cache(maxsize=None)
def exponential(x, p, precision):
    assert x % p == 0
    q = p**precision
    a = 1
    unit = 1
    power = 0
    residue = 1
    # v_p(x^i / i!) >= i/2 at these primes.
    for i in range(1, 2*precision):
        b = valuation(i, p, precision)
        unit = unit*(i//p**b) % q
        power += b
        residue = residue*(x//p) % q
        if i-power < precision:
            a += residue*p**(i-power)*pow(unit, -1, q)
    return a % q


class CyclicLog:
    """Sum log(1-delta*A*X/(1-A*X)) at *all* roots of order dividing L.

    For H_i = sum X^(-u) (A*X/(1-A*X))^i, i>=1, compute p^i H_i.
    Their unscaled generating series sum H_i Y^(i-1) equals
        L A^u (1+Y)^(u-1) / (1-A^L (1+Y)^L).
    This is a finite Fourier identity for 1<=u<L. No limiting formula
    or cyclotomic truncation of the individual logs is used.
    """

    def __init__(self, p, k, w, ell, weight=0):
        assert w % p and ell >= 1
        self.p, self.k, self.ell = p, k, ell
        self.L = p**(k+1)
        self.mod = p**(k+1)
        self.n = (2*(k+1)+ell-1)//ell
        self.wide = p**(2*k+3)
        a = pow(exponential(p, p, 2*k+3), w, self.wide)
        a = a*pow(1+p, -weight*p**k, self.wide) % self.wide
        self.a = a % self.mod
        b = pow(a, self.L, self.wide)
        d, r = divmod(1-b, self.L*p)
        assert not r and d % p
        self.rev = pow(d, -1, self.mod)
        self.coeff = [0]
        for i in range(1, self.n):
            c, r = divmod(p**(i-1)*comb(self.L, i), self.L)
            assert not r
            self.coeff.append(c*b*self.rev % self.mod)

    def __call__(self, u):
        assert 1 <= u < self.L and u % self.p
        p = self.p
        h = [0]
        total = 0
        a = pow(self.a, u, self.mod)*self.rev
        for i in range(1, self.n):
            t = a*p**(i-1)*comb(u-1, i-1)
            t += sum(self.coeff[v]*h[i-v] for v in range(1, i))
            h.append(t % self.mod)
            j = valuation(i, p, self.n)
            total -= h[i]*p**(self.ell*i-j)*pow(i//p**j, -1, self.mod)
        return total % self.mod


def differences(p, k):
    f = CyclicLog(p, k, 1+p, 1)
    m = (3*k+10)*(p-1)
    v = [f(1+p*i) for i in range(m+1)]
    assert any(v)
    for depth in range(1, m+1):
        v = [(y-x) % f.mod for x, y in zip(v, v[1:])]
        if not any(v):
            break
    assert not any(v)
    print(f"p={p}, k={k}: first zero row {depth}, required by row {m}")


def check_columns(p, k):
    ell = (k+2)//2
    bound = (p-1)*((k-1)//2)//(2*p-1)
    q = p**(k+1)
    args = [u for u in range(1, max(12, bound+1)) if u % p]
    if p == 3 and k == 1:
        args = [1, 2, 4, 5, 7, 8]
    columns = []
    alpha = exponential(p, p, k+1)
    weights = (0, 7, -13) if p == 11 else (0,)
    for j in range(bound+1):
        w = 1+p*j
        for n in weights:
            f = CyclicLog(p, k, w, ell, n)
            y = [w*f(u) % q for u in args]
            assert y == [p**ell*pow(alpha, w*u, q) % q for u in args]
        columns.append(y)

    poly = [1]
    for m in range(bound+1):
        a = valuation(factorial(m), p, k+1)
        scale = p**(k-ell-2*m-a)
        column = [scale*sum(c*columns[i][j] for i, c in enumerate(poly)) % q
                  for j in range(len(args))]
        assert column == [p**k*(factorial(m)//p**a*comb(u, m) % p) for u in args]
        if m % p:
            assert all(x == 0 for u, x in zip(args, column) if u < m)
            assert column[args.index(m)] != 0
        root = pow(alpha, p*m, q)
        poly = [(a-root*b) % q for a, b in zip([0]+poly, poly+[0])]
    count = max(1, bound-bound//p)
    print(f"p={p}, k={k}: all {bound+1} binomial columns, {count} certified independent")


if __name__ == "__main__":
    for p in (3, 5, 11):
        differences(p, 15)
        for k in (1, 2, 7, 24, 64, 128):
            check_columns(p, k)

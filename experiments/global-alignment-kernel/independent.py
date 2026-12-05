"""Independent exact checks by path enumeration and rational elimination."""

from collections import Counter
from fractions import Fraction
from math import comb


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)
    print("PASS ", message)


def paths(m, n):
    """Every path of unit H/V/D steps from cell (0,0) to (m-1,n-1), as a tuple of visited cells."""
    out = []

    def rec(i, j, acc):
        if i == m - 1 and j == n - 1:
            out.append(tuple(acc))
            return
        for di, dj in ((1, 0), (0, 1), (1, 1)):
            a, b = i + di, j + dj
            if a < m and b < n:
                acc.append((a, b))
                rec(a, b, acc)
                acc.pop()

    rec(0, 0, [(0, 0)])
    return out


def ga(x, y, k):
    """GA kernel by explicit enumeration: sum over paths of the product of k over visited cells."""
    total = 0
    for p in paths(len(x), len(y)):
        prod = 1
        for i, j in p:
            prod *= k(x[i], y[j])
        total += prod
    return total


def ga_dp(x, y, k):
    """Same kernel via the usual recursion for comparison with the enumeration."""
    m, n = len(x), len(y)
    M = [[0] * n for _ in range(m)]
    for i in range(m):
        for j in range(n):
            s = 1 if i == j == 0 else ((M[i - 1][j] if i else 0) + (M[i][j - 1] if j else 0)
                                       + (M[i - 1][j - 1] if i and j else 0))
            M[i][j] = k(x[i], y[j]) * s
    return M[m - 1][n - 1]


def gram(words, k):
    return [[ga(a, b, k) for b in words] for a in words]


def quad(v, A):
    return sum(v[i] * v[j] * A[i][j] for i in range(len(v)) for j in range(len(v)))


def psd_witness(A):
    """Exact symmetric elimination. Returns None iff A is PSD, otherwise x with x^T A x < 0."""
    n = len(A)
    S = [[Fraction(a) for a in row] for row in A]
    T = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]  # S[i][j] == T[i]^T A T[j] for i,j >= k
    for k in range(n):
        p = S[k][k]
        if p < 0:
            return T[k]
        if p == 0:
            for j in range(k + 1, n):
                if S[k][j] != 0:
                    a = -(S[j][j] + 1) / (2 * S[k][j])  # (a T_k + T_j)^T A (a T_k + T_j) = -1
                    return [a * s + t for s, t in zip(T[k], T[j])]
            continue
        for i in range(k + 1, n):
            f = S[i][k] / p
            if f:
                for j in range(k, n):
                    S[i][j] -= f * S[k][j]
                T[i] = [t - f * u for t, u in zip(T[i], T[k])]
    return None


def not_psd(A):
    x = psd_witness(A)
    return x is not None and quad(x, A) < 0


def main():
    q = Fraction(15, 16)

    # A. Enumeration sanity and the stretch lemma (exact, finite ranges).
    check(all(len(paths(m, n)) == sum(comb(m - 1, j) * comb(n - 1, j) * 2 ** j for j in range(min(m, n)))
              for m in range(1, 7) for n in range(1, 7)),
          "path enumeration gives the Delannoy counts, m,n <= 6")
    ok = True
    for m in range(1, 6):
        for n in range(1, 6):
            cells = Counter(len(p) for p in paths(m, n))
            for L in range(1, 16):
                lhs = sum(c * comb(L - 1, s - 1) for s, c in cells.items())
                ok = ok and lhs == comb(L - 1, m - 1) * comb(L - 1, n - 1)
    check(ok, "stretch lemma: sum_c N(m,n,c) C(L-1,c-1) = C(L-1,m-1) C(L-1,n-1), m,n <= 5, L <= 15")

    # B. Negative witness: k = q^((a-b)^2), q = 15/16, X_i = (i, i+5), v = (1,-3,3,-1).
    X = [(i, i + 5) for i in range(4)]
    v = [1, -3, 3, -1]
    poly = Counter()  # v^T K v = sum_e poly[e] q^e, accumulated path by path in integers
    for i in range(4):
        for j in range(4):
            for p in paths(2, 2):
                poly[sum((X[i][a] - X[j][b]) ** 2 for a, b in p)] += v[i] * v[j]
    poly = {e: c for e, c in poly.items() if c}
    check(poly == {0: 20, 2: -30, 8: 12, 17: 12, 18: -32, 22: -2, 25: 40, 38: -30, 57: 12, 82: -2},
          "v^T K v = 20-30q^2+12q^8+12q^17-32q^18-2q^22+40q^25-30q^38+12q^57-2q^82")
    check(sum(poly.values()) == 0, "that polynomial vanishes at q = 1")
    degree = max(poly)
    denominator = 16 ** degree
    num = sum(c * 15 ** e * 16 ** (degree - e) for e, c in poly.items())
    check(-21 * denominator < 1000 * num and 50 * num < -denominator,
          f"16^{degree} * v^T K v = {num}, certifying the claimed interval")
    kq = lambda a, b: q ** ((a - b) ** 2)
    K = gram(X, kq)
    check(quad(v, K) == Fraction(num, denominator)
          and all(K[i][j] == ga_dp(X[i], X[j], kq) for i in range(4) for j in range(4)),
          "Fraction path sum and the recursion reproduce the same exact value")
    hq = lambda a, b: kq(a, b) / (1 + kq(a, b))
    hv = quad(v, [[hq(a, b) for b in range(4)] for a in range(4)])
    check(hv < 0, f"h = k/(1+k) is not PSD on letters {{0,1,2,3}}: v^T h v = {hv}")

    # C. Positive control: k = g/(2-g) with g = q^((a-b)^2), hence h = g/2 is PSD.
    def kp(a, b):
        g = q ** ((a - b) ** 2)
        return g / (2 - g)

    check(psd_witness([[kp(a, b) / (1 + kp(a, b)) for b in range(9)] for a in range(9)]) is None,
          "control: h = g/2 is PSD on letters 0..8")
    W = X + [(0,), (1, 2, 3), (6, 5)]
    G = gram(W, kp)
    check(all(G[i][j] == ga_dp(W[i], W[j], kp) for i in range(len(W)) for j in range(len(W))),
          "control: enumeration == recursion")
    check(psd_witness(G) is None, f"control: K Gram on {len(W)} words is PSD (exact elimination)")
    check(quad(v + [0] * (len(W) - len(v)), G) >= 0, "control: the same v gives v^T K v >= 0")

    # D. Constant words over {a, b}: k(a,a) = 1, k(b,b) = 9, k(a,b) = t.
    def two(t):
        return lambda x, y: 1 if x == y == "a" else 9 if x == y == "b" else t

    def hmat(t):
        return [[Fraction(1, 2), Fraction(t, 1 + t)], [Fraction(t, 1 + t), Fraction(9, 10)]]

    check(psd_witness([[1, 3], [3, 9]]) is None and not_psd(hmat(3)), "t=3: k is PSD but h is not")
    val = quad([3, 1, -1], gram(["a", "aa", "b"], two(3)))
    check(val < 0, f"t=3: constant words a, aa, b with coefficients (3,1,-1) give {val}")
    words = [c * m for c in "ab" for m in range(1, 6)]
    check(psd_witness(hmat(2)) is None and psd_witness(gram(words, two(2))) is None,
          "t=2: h is PSD (det 1/180) and K Gram on a^m, b^m (m <= 5) is PSD")


if __name__ == "__main__":
    main()

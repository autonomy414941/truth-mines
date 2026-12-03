"""Independent dynamic programming and inclusion-exclusion check of board loads."""

from fractions import Fraction
from math import comb, factorial


def count_block_subsets(k, c, m):
    """Number of m-subsets of c blocks of size k hitting every block at least once."""
    if c == 0:
        return 1 if m == 0 else 0
    if m < c or m > c * k:
        return 0
    dp = [0] * (m + 1)
    dp[0] = 1
    for _ in range(c):
        ndp = [0] * (m + 1)
        for s in range(m + 1):
            if dp[s] == 0:
                continue
            for t in range(1, min(k, m - s) + 1):
                ndp[s + t] += dp[s] * comb(k, t)
        dp = ndp
    ie = sum(((-1) ** r) * comb(c, r) * comb((c - r) * k, m) for r in range(c + 1))
    assert dp[m] == ie
    return dp[m]


def build_orbit_table(k):
    """Return list of (d, c, z, h, j, count) for all non-empty (d, c, z) classes on local board."""
    rows = []
    board_size = k * k + k - 1
    for d in range(k):
        j = k - d
        total_d = 0
        for z in range(min(d, k - 1) + 1):
            m = d - z
            for c in range(0, min(k, m) + 1):
                cnt_blocks = count_block_subsets(k, c, m)
                if cnt_blocks == 0:
                    continue
                cnt = comb(k - 1, z) * comb(k, c) * cnt_blocks
                rows.append((d, c, z, d - c, j, cnt))
                total_d += cnt
        assert total_d == comb(board_size, d)
    return rows


def exact_loads(k, s, b, orbit_table):
    """Compute exact normalized loads (L_F, L_J, L_D) using exact binomial weights."""
    u = s - k + 1
    K = k ** k
    LF = LJ = LD = Fraction(0)
    for d, c, z, h, j, cnt in orbit_table:
        W = cnt * Fraction(comb(b, j), comb(s - c, k - c))
        if z > 0:
            LF += W * (z + 1) / K
            LJ += W * (k - 1 - z) * u / ((k - 1) * K)
        else:
            LF += W * Fraction(k * (k - 1 - h), k - 1) / K
            LD += W * Fraction(k * h, k - 1) * (2 * u) / ((k - 1) ** 2 * K)
    return LF, LJ, LD


def majorant_loads(k, u_val, q_val, orbit_table):
    """Compute exact normalized loads using the monotone majorant w <= (k-c)!/j! * q^j * u^(-h)."""
    K = k ** k
    LF = LJ = LD = Fraction(0)
    inv_u = Fraction(1, u_val)
    for d, c, z, h, j, cnt in orbit_table:
        base = cnt * Fraction(factorial(k - c), factorial(j)) * (q_val ** j)
        if z > 0:
            assert h >= 1
            LF += base * (inv_u ** h) * (z + 1) / K
            LJ += base * (inv_u ** (h - 1)) * (k - 1 - z) / ((k - 1) * K)
        else:
            LF += base * (inv_u ** h) * Fraction(k * (k - 1 - h), k - 1) / K
            if h >= 1:
                LD += base * (inv_u ** (h - 1)) * Fraction(2 * k * h, (k - 1) ** 3) / K
    return LF, LJ, LD


def verify():
    k = 5
    all_buckets = build_orbit_table(k)
    active = [row for row in all_buckets if row[1] > 0]
    # The auditor also charged nonnegative loads to impossible width-zero traces.
    # This stricter test has slightly larger loads than the published table.
    for name, buckets in (("positive width", active), ("all subsets", all_buckets)):
        values = [exact_loads(k, s, 1 + (s + 1) // 6, buckets) for s in range(138, 504)]
        maxima = tuple(max(column) for column in zip(*values))
        tail = majorant_loads(k, 500, Fraction(511, 3000), buckets)
        assert max(maxima) < 1 and max(tail) < 1
        assert exact_loads(k, 137, 24, buckets)[0] > 1
        if buckets is active:
            assert maxima == (Fraction(323349843, 324690100), Fraction(268777, 583975),
                              Fraction(104701, 747488))
            assert tail == (Fraction(9318693927777857, 10125000000000000),
                            Fraction(121688084161, 281250000000),
                            Fraction(357922203751, 2700000000000))
        print(f"{name}: 366 endpoints, the infinite tail and the negative control passed.")


if __name__ == "__main__":
    verify()

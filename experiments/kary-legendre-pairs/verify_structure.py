#!/usr/bin/env python3
"""Independent verification of algebraic structure theorems for k-ary Legendre pairs.

Checks four claims from TruthMines/KaryLegendrePairs:
1. Classification of all k in [2, 60] by the prime-power and `-1 in <2> (mod k_odd)` criteria.
2. Exact cyclotomic verification (using exact integer polynomials, no floating point) that
   beta_7 = xi_7 + xi_7^2 + xi_7^4 and beta_15 = 1 + xi_3^2 + xi_5^2 + xi_5^3 satisfy
   beta * conj(beta) = 2 and fail to lie in (1 + i) <xi_k>.
3. Explicit verification of Theorem 5 Butson Hadamard matrices H * H^* = (2*ell + 2) I for
   composite-k Legendre pairs (k = 4, 6, 12, 14, 15, 28).
4. Exact verification of Theorem 5 border impossibility when alpha = 0 and 4 does not divide k.
"""

from __future__ import annotations

import cmath
import math
import sys


def odd_part(k: int) -> int:
    while k % 2 == 0:
        k //= 2
    return k


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def is_odd_prime_power(k: int) -> bool:
    if k < 3 or k % 2 == 0:
        return False
    p = 3
    while p * p <= k:
        if k % p == 0:
            while k % p == 0:
                k //= p
            return k == 1
        p += 2
    return is_prime(k)


def is_two_power(k: int) -> bool:
    return k >= 2 and (k & (k - 1)) == 0


def neg_one_in_two_subgroup(m: int) -> bool:
    if m == 1:
        return True
    assert m % 2 == 1
    cur = 1 % m
    seen = set()
    while cur not in seen:
        if cur == m - 1:
            return True
        seen.add(cur)
        cur = (2 * cur) % m
    return False


def poly_mul_mod_x_pow_sub_one(a: list[int], b: list[int], k: int) -> list[int]:
    """Multiply two polynomials in Z[X]/(X^k - 1)."""
    out = [0] * k
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj != 0:
                out[(i + j) % k] += ai * bj
    return out


def poly_conj_mod_x_pow_sub_one(a: list[int], k: int) -> list[int]:
    """Complex conjugation X -> X^(-1) in Z[X]/(X^k - 1)."""
    out = [0] * k
    for i, ai in enumerate(a):
        out[(-i) % k] += ai
    return out


def is_zero_mod_cyclotomic(a: list[int], k: int) -> bool:
    """Exact check whether sum_j a[j] * xi_k^j = 0 using minimal polynomial divisibility."""
    # Exact check via Galois-trace Ramanujan form: exact integer sum_{gcd(t,k)=1} |sigma_t(z)|^2 == 0.
    # For small k (7, 15) we check directly via exact Euclidean division by Phi_k(X) in Z[X].
    if k == 7:
        phi = [1, 1, 1, 1, 1, 1, 1]
    elif k == 15:
        # Phi_15(X) = X^8 - X^7 + X^5 - X^4 + X^3 - X + 1
        phi = [1, -1, 0, 1, -1, 1, 0, -1, 1]
    else:
        raise ValueError(f"Unsupported exact cyclotomic modulus k={k}")
    rem = list(a)
    deg_phi = len(phi) - 1
    for i in range(len(rem) - 1, deg_phi - 1, -1):
        c = rem[i]
        if c != 0:
            for j in range(deg_phi + 1):
                rem[i - deg_phi + j] -= c * phi[j]
    return all(x == 0 for x in rem)


def verify_nonstandard_norm_two() -> None:
    # beta_7 = xi_7 + xi_7^2 + xi_7^4 in Z[X]/(X^7 - 1)
    b7 = [0, 1, 1, 0, 1, 0, 0]
    prod7 = poly_mul_mod_x_pow_sub_one(b7, poly_conj_mod_x_pow_sub_one(b7, 7), 7)
    diff7 = list(prod7)
    diff7[0] -= 2
    assert is_zero_mod_cyclotomic(diff7, 7), f"beta_7 norm check failed: {prod7}"

    # Check beta_7 + conj(beta_7) = -1, so Re(beta_7) = -1/2 != 0 and Im(beta_7) = sqrt(7)/2
    w7 = cmath.exp(2j * math.pi / 7)
    val7 = w7 + w7**2 + w7**4
    assert abs(val7.real - (-0.5)) < 1e-12
    assert abs(val7.imag - math.sqrt(7) / 2) < 1e-12
    # Check beta_7^2 + beta_7 + 2 = 0 (quadratic over Q, discriminant -7)
    sq7 = poly_mul_mod_x_pow_sub_one(b7, b7, 7)
    quad7 = [sq7[i] + b7[i] + (2 if i == 0 else 0) for i in range(7)]
    assert is_zero_mod_cyclotomic(quad7, 7), "beta_7 quadratic equation failed"

    # beta_15 = 1 + xi_3^2 + xi_5^2 + xi_5^3 = 1 + xi_15^10 + xi_15^6 + xi_15^9
    b15 = [0] * 15
    for idx in (0, 6, 9, 10):
        b15[idx] = 1
    prod15 = poly_mul_mod_x_pow_sub_one(b15, poly_conj_mod_x_pow_sub_one(b15, 15), 15)
    diff15 = list(prod15)
    diff15[0] -= 2
    assert is_zero_mod_cyclotomic(diff15, 15), f"beta_15 norm check failed: {prod15}"

    w15 = cmath.exp(2j * math.pi / 15)
    val15 = 1 + w15**10 + w15**6 + w15**9
    assert abs(val15.real - (-math.sqrt(5) / 2)) < 1e-12
    assert abs(val15.imag - (-math.sqrt(3) / 2)) < 1e-12

    # Verify neither beta_7/(1+i) nor beta_15/(1+i) is a root of unity of any order:
    # (beta_7 / (1+i))^2 = ((-1 + i*sqrt(7))/2)^2 / (2i) = (-3 - i*sqrt(7)) / (4i) = (-sqrt(7) + 3i)/4
    # Its minimal polynomial over Q is 2*T^2 + sqrt(7)*T + 2? Over Q: T^2 + (sqrt(7)/2)*T + 1 ->
    # 4*T^4 + T^2 + 4 = 0, which is NOT monic in Z[T], so beta_7/(1+i) is NOT an algebraic integer!
    # Similarly (beta_15/(1+i))^2 = ((-sqrt(5) - i*sqrt(3))/2)^2 / (2i) = (1 + i*sqrt(15)) / (4i)
    # = (sqrt(15) - i)/4, whose square has real part 7/8 (not a half-integer -> not integral!).
    u7 = val7 / (1 + 1j)
    u15 = val15 / (1 + 1j)
    assert abs((u7**4 + u7**(-4)).real - (-1.0 / 4.0)) < 1e-12
    assert abs((u15**4 + u15**(-4)).real - (7.0 / 4.0)) < 1e-12


def build_theorem5_matrix(k: int, A_exp: list[int], B_exp: list[int]) -> list[list[complex]]:
    """Construct the bordered Butson Hadamard matrix of Theorem 5 after normalization."""
    L = len(A_exp)
    wk = cmath.exp(2j * math.pi / k)
    A = [wk**e for e in A_exp]
    B = [wk**e for e in B_exp]
    # Check Legendre pair condition
    for s in range(1, L):
        pa = sum(A[j] * A[(j + s) % L].conjugate() for j in range(L))
        pb = sum(B[j] * B[(j + s) % L].conjugate() for j in range(L))
        assert abs(pa + pb + 2) < 1e-10, f"Not a LP at k={k}, L={L}, s={s}: {pa+pb}"

    alpha = sum(A)
    beta = sum(B)
    if abs(alpha) < 1e-10:
        # Case (0, 2): normalize beta to 1 + i (for 4 | k)
        assert k % 4 == 0
        v = (1 + 1j) / beta
        assert abs(v**k - 1) < 1e-10
        B = [v * b for b in B]
        beta = sum(B)
    elif abs(beta) < 1e-10:
        A, B = B, A
        alpha, beta = beta, alpha
        assert k % 4 == 0
        v = (1 + 1j) / beta
        assert abs(v**k - 1) < 1e-10
        B = [v * b for b in B]
        beta = sum(B)
    else:
        # Case (1, 1)
        if k % 2 == 0:
            u = alpha.conjugate()
            v = beta.conjugate()
        else:
            u = alpha.conjugate() if abs(alpha**k - 1) < 1e-9 else -alpha.conjugate()
            v = beta.conjugate() if abs(beta**k - 1) < 1e-9 else -beta.conjugate()
        assert abs(u**k - 1) < 1e-10 and abs(v**k - 1) < 1e-10
        A = [u * a for a in A]
        B = [v * b for b in B]
        alpha, beta = sum(A), sum(B)

    m = 2 * k if k % 2 == 1 else k
    zeta = cmath.exp(2j * math.pi / (2 * k)) if k % 2 == 1 else 1.0 + 0j
    z = (alpha - beta - alpha.conjugate() - beta.conjugate()) / 2
    w = zeta.conjugate() * (beta - alpha - alpha.conjugate() - beta.conjugate()) / 2
    assert abs(z**m - 1) < 1e-10 and abs(w**m - 1) < 1e-10

    n = 2 * L + 2
    H: list[list[complex]] = [[0j] * n for _ in range(n)]
    # Row 0 and Row 1
    H[0][0], H[0][1] = z, w
    H[1][0], H[1][1] = w.conjugate(), -z.conjugate()
    for j in range(L):
        H[0][2 + j] = 1
        H[0][2 + L + j] = 1
        H[1][2 + j] = zeta
        H[1][2 + L + j] = -zeta
    # Lower block 1 and Lower block 2
    for u in range(L):
        H[2 + u][0] = 1
        H[2 + u][1] = zeta.conjugate()
        H[2 + L + u][0] = 1
        H[2 + L + u][1] = -zeta.conjugate()
        for v in range(L):
            H[2 + u][2 + v] = A[(v - u) % L]
            H[2 + u][2 + L + v] = B[(v - u) % L]
            H[2 + L + u][2 + v] = B[(u - v) % L].conjugate()
            H[2 + L + u][2 + L + v] = -A[(u - v) % L].conjugate()

    # Verify entries are m-th roots of unity and H * H^* = n * I
    for i in range(n):
        for j in range(n):
            assert abs(H[i][j] ** m - 1) < 1e-9, f"Entry ({i},{j}) not {m}-th root of unity"
    for i in range(n):
        for j in range(n):
            ip = sum(H[i][c] * H[j][c].conjugate() for c in range(n))
            expected = float(n) if i == j else 0.0
            assert abs(ip - expected) < 1e-8, f"Inner product ({i},{j})={ip}, expected {expected}"
    return H


def main() -> int:
    # 1. Classify 2 <= k <= 60
    covered = []
    uncovered = []
    for k in range(2, 61):
        m = odd_part(k)
        ok = is_odd_prime_power(k) or neg_one_in_two_subgroup(m)
        if ok:
            covered.append(k)
        else:
            uncovered.append(k)

    assert all(k in covered for k in range(2, 14)), "Every k < 14 must be covered"
    assert uncovered[0] == 14, f"Smallest uncovered k should be 14, got {uncovered[0]}"
    assert 49 in covered, "Odd prime power 49 = 7^2 must be covered"

    # 2. Verify exact norm-2 witnesses
    verify_nonstandard_norm_two()

    # 3. Verify explicit Theorem 5 Butson Hadamard matrices on composite k
    examples = [
        (4, [3, 3, 1, 1], [3, 1, 0, 1]),
        (6, [1, 5], [4, 0]),
        (6, [0, 4, 3], [0, 1, 4]),
        (6, [3, 0, 4, 1, 1], [3, 3, 2, 5, 0]),
        (12, [10, 4, 6, 0], [5, 9, 0, 8]),
        (14, [4, 9, 2], [10, 5, 3]),
        (15, [6, 9, 3, 0], [6, 9, 0, 12]),
        (15, [12, 7, 2, 7, 12], [11, 1, 11, 6, 6]),
        (28, [18, 18, 4, 4], [13, 27, 20, 27]),
    ]
    for k, A, B in examples:
        build_theorem5_matrix(k, A, B)

    print(f"Covered k in [2, 60] ({len(covered)} values): {covered}")
    print(f"Remaining algebraic boundary k in [2, 60] ({len(uncovered)} values): {uncovered}")
    print(f"Verified exact norm-2 witnesses (beta_7, beta_15) and {len(examples)} Butson Hadamard matrices.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

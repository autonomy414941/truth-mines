# Erdős Problem 203: the covering route

Erdős #203 asks whether some m with gcd(m, 6) = 1 makes every 2^k·3^l·m + 1 composite. These scripts measure how far a covering-congruence certificate can get, using primes alone and also with the algebraic factors available when m = x^D.

This folder makes no claim about Erdős #203 itself and contains no Lean code. It supports the route-level findings on the board card `erdos-203-two-three-covering`.

## Model
A prime p ≥ 5 with target t covers a coset of L_p = {(k,l) : 2^k·3^l ≡ 1 (mod p)}. That lattice has cyclic quotient of order n_p = lcm(ord_p 2, ord_p 3).
- A covering with period dividing N can use only the primes dividing gcd(2^N − 1, 3^N − 1).
- If L_p + L_q = Z², two cosets meet in density exactly 1/(n_p·n_q), whatever the targets. The Hunter–Worsley inequality turns these forced overlaps into an upper bound on the covered fraction.

## Scripts
- `orders.py [B]`: tabulates ord_p 2, ord_p 3 and n_p for 5 ≤ p < B (default 2·10⁷, about 30 s). It writes the pickle that the other scripts read.
- `routes.py N...`: rigorous checks for each N:
  - completeness of the prime list (cofactor 1);
  - S(N);
  - the Hunter–Worsley bound;
  - the exact maximum density of a direction-compatible family (maximum-weight clique).
- `greedy.py N D PASSES [M]`: heuristic greedy plus local search (not a proof). It runs on the full grid, or on M sampled points.
- `greedy1d.py N USE3`: the same greedy on the 1D Sierpiński problem, for calibration.

## Results (18 Dec 2026)

**Rigorous** (`routes.py`):

| N | S(N) | Hunter–Worsley bound | Max direction density |
|---|---|---|---|
| 5040 | 1.0214 | 0.8424 | 0.3550 |
| 55440 | 1.1630 | 0.9503 | 0.4459 |
| 110880 | 1.1777 | 0.9613 | 0.4459 |
| 166320 | 1.1913 | 0.9721 | 0.4459 |
| 277200 | 1.2086 | 0.9860 | 0.4459 |
| 360360 | 1.1403 | 0.9331 | 0.4261 |
| 720720 | 1.2490 | 1.0171 | 0.4469 |

- S(2520) = 0.9171, so no covering of any kind has a period dividing 2520.
- Prime-only coverings cannot have a period dividing 277200 or 360360.
- No covering that factors through a single linear form exists for N dividing 720720.

**Heuristic** (`greedy.py`). The prime-only greedy leaves uncovered:

| N | Uncovered |
|---|---|
| 5040 | 0.282 |
| 55440 | 0.239 |
| 720720 | 0.213 |
| 21,621,600 | 0.187 |

- This is about 0.75·e^(−S) at each period.
- With m = x^D at N = 5040, the greedy does worse: 0.299 for D = 3 and 0.297 for D = 105.
- Calibration (`greedy1d.py`): the 1D Sierpiński greedy reaches a full covering at N = 24 using p = 3, and at N = 720 without p = 3.

# Exact Count-$n$ Complete $\mathrm{EFX}_0$ Multiplicity Certificates (`additive-efx-existence`)

Deterministic Python verification suite accompanying [`TruthMines/Results/AdditiveEFX`](../../TruthMines/Results/AdditiveEFX/README.md).

## What `verify.py` Verifies

1. **Exact Monotonicity Branch-and-Bound vs. Exhaustive $n^m$ Brute-Force Equivalence (`IsEFX0` and `IsEFXPos`)**:
   - Cross-validates `enumerate_efx0_bnb` against full $n^m$ brute-force enumeration across seeded nonnegative profiles (including zero-valued goods) on $(3, 4), (3, 5), (4, 5), (4, 6)$ for both strong zero-tolerant `IsEFX0` (Neoh–Teh Definition 2.2) and Caragiannis et al. positive-good `IsEFXPos`.
   - Certifies strict separation between `IsEFX0` and `IsEFXPos` when zero-valued goods are present (`--tamper-zero-good` negative test).
2. **Closed-Form Universal Count-$n$ Realization (`sharpPosProfile(n, m)`)**:
   - Independently reimplements and evaluates `sharpPosProfile(n, m)` (matching the Lean 4 specification, without reading Lean artifacts) across all $49$ parameter pairs $1 \le n \le 7$, $n + 1 \le m \le n + 7$ (up to $7 \times 14$, including full $n^m$ brute-force enumeration on all $26$ pairs with $n^m \le 65{,}536$, such as $4^7 = 16{,}384$, $4^8 = 65{,}536$, and $5^6 = 15{,}625$).
   - Confirms strict positivity (`v[i][g] >= 1`) and exact set equality of both `IsEFX0` and `IsEFXPos` complete allocations with the $n$ canonical floating-marker assignments `sharpAssign(n, m, t)` (`0 <= t < n`), plus a negative tamper test (`--tamper-sharp-rank`) replacing the cyclic tournament rank with a linear rank.
3. **Closed-Form Scale & Off-Diagonal Rank Margin Audit (`1 <= n <= 25`, `n + 1 <= m <= n + 35`)**:
   - Checks scale-separation, sandwich, own-trophy dominance, and off-diagonal rank-multiset (`{1, ..., n-1}`) inequalities corresponding to `MultiplicityProfile.lean` and `MultiplicitySharpness.lean` across $875$ parameter pairs up to $25 \times 60$ (verifies the sorted multiset of off-diagonal ranks, not the cyclic relation $\mathrm{rank}(i, j) = (i - j) \bmod n$).

## Running

```sh
python3 -E -B -O tools/verify_certificates.py certificates/additive-efx-existence --tier standard
```

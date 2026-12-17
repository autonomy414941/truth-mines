# Three-Dimensional Arbitrary-Norm Kreiss Matrix Constant (`C(3) = 27/4`)

Computational proof certificate family discharging the bounded-regime cubic resolvent cover hypothesis `TruthMines.ArbitraryNormCubicKreiss.CubicSharpBanach.BoundedCubicResolventCoverHolds` for the exact three-dimensional arbitrary-norm Kreiss matrix constant

$$C(3) = \frac{27}{4} = 6.75 < 3e \approx 8.154845.$$

## Connection to the Lean 4 Formalization

In [`TruthMines/ArbitraryNormCubicKreiss/`](../../TruthMines/ArbitraryNormCubicKreiss/):

- **`SecondPower.lean`** proves unconditionally in Lean 4 that $\|A^k\| \le \frac{27}{4} K(A)$ for $k \in \{0, 1, 2\}$ on every complex Banach space, and **`NilpotentLowerBounds.lean`** constructs a concrete 3-dimensional complex normed space attaining $\sup_{k \ge 0} \|A^k\| / K(A) = \frac{27}{4}$ (and extends this to every 3-dimensional complex normed space via linear equivalence and operator-norm pushforward).
- **`LargeU.lean`** proves unconditionally in Lean 4 that $\|A^k\| \le \frac{27}{4} K(A)$ for all $k \ge 3$ whenever the normalized spectral gap $u = \frac{k(1 - \rho)}{\rho} \ge 28$.
- **`CubicSharpBanach.lean`** performs root permutation, complex-conjugate Banach-space (`ConjSpace`) WLOG reduction ($a = \rho \in (0, 1)$, $|b| \le \rho$, $|c| \le \rho$, $\operatorname{Im} c \le 0$, $|\rho - b| \le |\rho - c|$), boundary continuity ($\rho \to 1^-$ and $\rho \to 0^+$), and Cayley-Hamilton specialization (`finrank ℂ E = 3`), reducing the entire remaining regime ($k \ge 3$, $0 < u < 28$) to the purely scalar complex inequality `BoundedCubicResolventCoverHolds` asserting that for every normalized configuration either `cubicTwoPointEnvelope` or `cubicThreePointEnvelope` (`Defs.lean`) is at most $\frac{27}{4}$.
- **`Main.lean`** derives `arbitraryNormKreissConstant_three` ($C(3) = 27/4$) and `arbitraryNormKreissConstant_three_lt_spijker` ($C(3) < 3 \exp 1$, strictly improving Spijker's 1991 bound $C(3) \le 3e$).

## Exhaustive Domain Partition (`grid.json`)

Writing $a = \rho$, $b = \rho(1 - w_b / k)$, $c = \rho(1 - w_c / k)$ with $w_b, w_c \in D_k = \{w \in \mathbb{C} : |1 - w/k| \le 1\}$, $\operatorname{Im} w_c \ge 0$, $d_b = |w_b| \le d_c = |w_c|$, $d_{bc} = |w_b - w_c|$, and radial damping $v_x = k(1 - |1 - w_x/k|) \ge 0$:

1. **Exterior Regime ($d_c \ge D_0 = 14$, $k \ge 7$, $0 < u < 28$):**
   For $k \in \{3, 4, 5, 6\}$, every $w \in D_k$ satisfies $|w| \le 2k \le 12 < 14$, so $d_c \ge 14$ is vacuous for $k \le 6$. For $k \ge 7$ (partitioned across 45 `exterior_k_bands` `[7,7]..[681,-1]` and 58 rational `u_bands` spanning $[0, 28]$), the triangle inequality $d_b + d_{bc} \ge d_c \ge 14 > 2 S_0 = \frac{19}{2}$ partitions $d_c \ge 14$ into four exhaustive subregimes:
   - **`DeepInterior`** ($\min(v_b, v_c) \ge V_0 = \frac{13}{2}$, $d_c \ge 14$): certified across all $45 \times 58 = 2{,}610$ `(k_band, u_band)` cells in closed form (global maximum `6.5199 <= 6.75`, verified identically by both `verify.cpp` and exact `Fraction` arithmetic in `verify_rational.py`).
   - **`T3`** ($d_b \ge \frac{19}{4}$, $d_{bc} \ge \frac{19}{4}$, $d_c \ge 14$, $\min(v_b, v_c) < \frac{13}{2}$).
   - **`T1`** ($0 \le d_b \le \frac{19}{4}$, $d_c \ge 14$).
   - **`T2`** ($0 \le d_{bc} \le \frac{19}{4}$, $\min(v_b, v_c) \le \frac{13}{2}$, $d_c \ge 14$).
2. **Compact Core ($0 \le d_b \le d_c \le D_0 = 14$, $k \ge 3$, $0 < u < 28$):**
   Partitioned across 49 contiguous `compact_k_bands` (`compact-a`: $k = 3..12$; `compact-b`: $k = 13..24$; `compact-c`: $k = 25..36$; `compact-d`: `[37,39]..[77,90]`; `compact-e`: `[91,110]..[681,-1]`, where `-1` denotes $\infty$) and 58 `u_bands`, certified by adaptive 4D branch-and-bound using first-order two-variable complex Taylor models (`TM1`) that combine Centered Lagrange interpolation, 2+1 Divided-Difference interpolation, and 18-term Centroid Hermite-Genocchi series with uniform $k$-band derivative enclosures.

## Files and Independent Verifiers

- `grid.json` — rational partition parameters (`target = 27/4`, `D0 = 14`, `S0 = 19/4`, `V0 = 13/2`, `V_cap = 8`, 58 `u_bands`, 45 `exterior_k_bands`, 49 `compact_k_bands`).
- `verify.cpp` — standalone C++20 verifier using hardware IEEE-754 `FE_UPWARD` outward directed rounding (`-frounding-math -ffp-contract=off`), inline-assembly optimization barriers, thread-local FPU rounding runtime self-tests on every worker thread, and pure rational exponential bounds (`exp_hi16`, zero `libm` transcendental calls).
- `verify_rational.py` — pure Python 3.12 standard-library exact `fractions.Fraction` + `math.isqrt` verifier (zero floating-point arithmetic, zero `assert` statements) auditing all `grid.json` partition invariants, independently certifying all 2,610 `DeepInterior` cells in exact `Fraction` arithmetic, and evaluating Lean's `cubicTwoPointEnvelope` and `cubicThreePointEnvelope` in $\mathbb{Q}(i)$ across 42 benchmark configurations.
- `manifest.toml` — declarative verification manifest (`bounded-cubic-resolvent-exterior-and-rational` in `tier = "standard"`, and `bounded-cubic-resolvent-compact-core` in `tier = "heavy"`).

## Running Locally

From the repository root:

```sh
# Run standard-tier checks (exact Fraction verifier + C++ exterior regime + negative tamper controls)
python3 -E -B -O tools/verify_certificates.py certificates/three-dim-kreiss-constant --tier standard

# Run all checks across standard and heavy tiers (including all 49 compact-core k-bands)
python3 -E -B -O tools/verify_certificates.py certificates/three-dim-kreiss-constant --tier all
```

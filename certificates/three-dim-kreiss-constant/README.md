# Three-Dimensional Arbitrary-Norm Kreiss Matrix Constant (`C(3) = 27/4`)

Computational proof certificate family discharging the bounded-regime cubic resolvent cover hypothesis `TruthMines.Results.ArbitraryNormCubicKreiss.BoundedCubicResolventCoverHolds` for the exact three-dimensional arbitrary-norm Kreiss matrix constant

$$C(3) = \frac{27}{4} = 6.75 < 3e \approx 8.154845.$$

For the full self-contained mathematical derivation linking `Defs.lean` and `CubicSharpBanach.lean` to every bound in `verify.cpp` and `verify_rational.py`, see [`DERIVATION.md`](DERIVATION.md).

## Connection to the Lean 4 Formalization

In [`TruthMines/Results/ArbitraryNormCubicKreiss/`](../../TruthMines/Results/ArbitraryNormCubicKreiss/):

- **`SecondPower.lean`** proves unconditionally in Lean 4 that $\|A^2\| \le \frac{27}{4} K(A)$ on every complex Banach space (with $k = 0$ and $k = 1$ via $\|A\| \le 4 K(A) \le \frac{27}{4} K(A)$ from `QuadraticKreissPowerBounds.FirstPower` assembled in **`CubicSharpBanach.lean`:375–385**), and **`NilpotentLowerBounds.lean`** proves the matching supremum lower bound $\frac{27}{4} \le \sup \|A^k\| / K(A)$ on every finite-dimensional complex normed space with $\dim_{\mathbb{C}} E \ge 3$ by constructing a 3-step nilpotent operator $N$ with $N^3 = 0$, $N^2 \ne 0$ and rescaling $A_b = b N$ as $b \to \infty$ via $\sup_{r > 1} (r - 1) r^{-3} = \frac{4}{27}$ at $r = \frac{3}{2}$.
- **`LargeU.lean`** proves unconditionally in Lean 4 that $\|A^k\| \le \frac{27}{4} K(A)$ for all $k \ge 3$ for any cubic-annihilated operator $(A - aI)(A - bI)(A - cI) = 0$ whenever the normalized spectral gap $u = \frac{k(1 - \rho)}{\rho} \ge 28$.
- **`CubicSharpBanach.lean`** performs root permutation, complex-conjugate Banach-space (`ConjSpace`) WLOG reduction ($a = \rho \in (0, 1)$, $|b| \le \rho$, $|c| \le \rho$, $\operatorname{Im} c \le 0$, $|\rho - b| \le |\rho - c|$), nilpotency at $\rho = 0$, radial $\eta$-dilation (`le_of_mul_pow_le_for_Ioo_cubic`) at $\rho = 1$, and Cayley-Hamilton specialization (`finrank ℂ E = 3`), reducing the entire remaining regime ($k \ge 3$, $0 < u < 28$) to the purely scalar complex inequality `BoundedCubicResolventCoverHolds` asserting that for every normalized configuration either `cubicTwoPointEnvelope` or `cubicThreePointEnvelope` (`CubicSharpBanach.lean:38–51`) is at most $\frac{27}{4}$.
- **`Main.lean`** derives `arbitraryNormKreissConstant_three` ($C(3) = 27/4$) and `arbitraryNormKreissConstant_three_lt_spijker` ($C(3) < 3 \exp 1$, strictly improving Spijker's 1991 bound $C(3) \le 3e$). Both the `standard`-tier exterior claim and the `heavy`-tier compact-core claim in `manifest.toml` are jointly required to discharge `BoundedCubicResolventCoverHolds`.

## Exhaustive Domain Partition (`grid.json`)

Writing $a = \rho$, $b = \rho(1 - w_b / k)$, $c = \rho(1 - w_c / k)$ with $w_b, w_c \in D_k = \{w \in \mathbb{C} : |1 - w/k| \le 1\}$, $\operatorname{Im} w_c \ge 0$, $d_b = |w_b| \le d_c = |w_c|$, $d_{bc} = |w_b - w_c|$, and radial damping $v_x = k(1 - |1 - w_x/k|) \ge 0$:

1. **Exterior Regime ($d_c \ge D_0 = 14$, $k \ge 7$, $0 < u < 28$):**
   For $k \in \{3, 4, 5, 6\}$, every $w \in D_k$ satisfies $|w| \le 2k \le 12 < 14$, so $d_c \ge 14$ is vacuous for $k \le 6$. For $k \ge 7$ (partitioned across 45 `exterior_k_bands` `[7,7]..[681,-1]` and 58 rational `u_bands` spanning $[0, 28]$), the triangle inequality $d_b + d_{bc} \ge d_c \ge 14 > 2 S_0 = \frac{19}{2}$ partitions $d_c \ge 14$ into four exhaustive subregimes:
   - **`DeepInterior`** ($\min(v_b, v_c) \ge V_0 = \frac{13}{2}$, $d_c \ge 14$): certified across all $45 \times 58 = 2{,}610$ `(k_band, u_band)` cells in closed form (global maximum `6.5905 <= 6.75`, verified by both `verify.cpp` and exact `Fraction` arithmetic in `verify_rational.py`).
   - **`T3`** ($d_b \ge \frac{19}{4}$, $d_{bc} \ge \frac{19}{4}$, $d_c \ge 14$, $\min(v_b, v_c) < \frac{13}{2}$).
   - **`T1`** ($0 \le d_b \le \frac{19}{4}$, $d_c \ge 14$).
   - **`T2`** ($0 \le d_{bc} \le \frac{19}{4}$, $\min(v_b, v_c) \le \frac{13}{2}$, $d_c \ge 14$).
2. **Compact Core ($0 \le d_b \le d_c \le D_0 = 14$, $k \ge 3$, $0 < u < 28$):**
   Partitioned across 49 contiguous `compact_k_bands` (`compact-a`: $k = 3..12$; `compact-b`: $k = 13..24$; `compact-c`: $k = 25..36$; `compact-d`: `[37,39]..[77,90]`; `compact-e`: `[91,110]..[681,-1]`, where `-1` denotes $\infty$) and 58 `u_bands`, certified by adaptive 4D branch-and-bound in `verify.cpp` combining a four-branch outward-rounded scalar metric pre-filter (`metric_compact_box_hi`: `3-RAY`, `2-RAY`, `M1`, `MSYM`) with first-order two-variable complex Taylor models (`TM1` in $(w_b, w_c)$ at a reference exponent $k_{\mathrm{ref}}$, plus `EBandBounds::m012` mean-value remainder enclosures in $t = 1/k$) evaluated via Centered Lagrange interpolation, 2+1 Divided-Difference interpolation, and 18-term Centroid Hermite-Genocchi series.

## Files and Verification Architecture

- `DERIVATION.md` — self-contained mathematical derivation of all coordinate changes, geometric identities, exterior bounds, and `TM1` compact-core enclosures.
- `grid.json` — rational partition parameters (`target = 27/4`, `D0 = 14`, `S0 = 19/4`, `V0 = 13/2`, `V_cap = 8`, 58 `u_bands`, 45 `exterior_k_bands`, 49 `compact_k_bands`).
- `verify.cpp` — exhaustive standalone C++20 verifier covering both the exterior regime (`DeepInterior`, `T3`, `T1`, `T2`) and the compact core (`compact-a`..`compact-e`) using hardware IEEE-754 `FE_UPWARD` outward directed rounding (`-frounding-math -ffp-contract=off`), inline-assembly `opaque` optimization barriers, thread-local FPU rounding runtime self-tests on every worker thread, and pure rational exponential bounds (`exp_hi16`, zero `libm` transcendental calls). Soundness of `T1`, `T2`, `T3`, and `CompactCore` rests exclusively on `verify.cpp` together with the C++ compiler honoring IEEE-754 `FE_UPWARD` directed rounding under `-O3 -frounding-math -ffp-contract=off`.
- `verify_rational.py` — pure Python 3.12 standard-library exact `fractions.Fraction` + `math.isqrt` audit script (zero `assert` statements; all acceptance comparisons and certificate bounds use exact rational arithmetic, converting to `float` only for diagnostic summary output) that audits all `grid.json` partition invariants, independently certifies all 2,610 `DeepInterior` cells in exact `Fraction` arithmetic, and evaluates Lean's exact `cubicTwoPointEnvelope` and `cubicThreePointEnvelope` in $\mathbb{Q}(i)$ across 42 benchmark configurations. (`T1`, `T2`, `T3`, and `CompactCore` are certified exclusively by `verify.cpp`.)
- `manifest.toml` — declarative verification manifest (`bounded-cubic-resolvent-exterior-and-rational` in `tier = "standard"`, and `bounded-cubic-resolvent-compact-core` in `tier = "heavy"`, jointly required to discharge `BoundedCubicResolventCoverHolds`; note that the `--tamper-d0` negative control exercises the explicit partition-parameter pin in `validate_grid_invariants`, while `--tamper-overclaim-target`, `--tamper-drop-u-band`, and `--tamper-drop-k-band` exercise target sharpness and band-coverage guards).

## Running Locally

From the repository root:

```sh
# Run standard-tier checks (~5 min using C++ std::thread workers capped at min(hardware_concurrency, 8): exact Fraction audit + C++ exterior regime + tamper controls)
python3 -E -B -O tools/verify_certificates.py certificates/three-dim-kreiss-constant --tier standard

# Run all checks across standard and heavy tiers (~18–21 min total using C++ std::thread workers capped at min(hardware_concurrency, 8), including all 49 compact-core k-bands)
python3 -E -B -O tools/verify_certificates.py certificates/three-dim-kreiss-constant --tier all
```

# Codimension-Five Lonely Runner Subtorus Spectra: Sharp `n ≥ 8` No-Free-Coordinate Collapse and `n ≥ 7` Top-Band Stabilization

Lean 4 formalization of the **sharp codimension-five no-free-coordinate loneliness threshold
(`ML(U) ≥ 1/6`, `D(U) ≤ 1/3` for all `n ≥ 8`, with two-sided sharpness certificates)** and
**unconditional `n ≥ 7` dimension-stabilization of the codimension-five Lonely Runner spectrum
across `(1/3, 1/2]`** for **Giri & Kravitz's Subtorus Codimension Problem** (Giri & Kravitz,
*Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, 343–361, Theorems 1.3–1.4, Conjecture 1.5 &
Problem 1.6; restated as Conjecture 1.1 in Trakulthongchai, `arXiv:2611.38398v1`, Nov 2026).

## Mathematical Context and Prior Literature

For a proper connected `k`-dimensional subtorus `U ⊆ 𝕋^n = (ℝ/ℤ)^n`, let
`ML(U) = sup_{x ∈ U} min_{1 ≤ j ≤ n} ‖x_j‖_{ℝ/ℤ}` (`subtorusMaxLoneliness U`) and
`D(U) = inf_{x ∈ U} max_{1 ≤ j ≤ n} |{x_j} - 1/2| = 1/2 - ML(U)` (`subtorusCenterDist U`). The
`k`-th order Lonely Runner spectrum is
`S_k(𝕋^n) = {D(U) : U ⊆ 𝕋^n is a proper k-dimensional connected subtorus}`
(`lonelyRunnerSpectrum k n`), and **Giri & Kravitz's Problem 1.6** asks whether
`S_k(𝕋^n) = S_{k + 1}(𝕋^{n + 1})` holds for all `1 ≤ k ≤ n` (equivalently, whether `S_{n - d}(𝕋^n)`
depends only on the codimension `d = n - k`, implying Conjecture 1.5
`acc(S_1(𝕋^n)) = S_1(𝕋^{n - 1})`).

Prior literature and boundaries up to codimension `d ≤ 5`:

* **Codimension `d ∈ {1, 2, 3, 4}`**: `d = 1` was settled by Giri & Kravitz (2026), `d = 2` across
  all `n ≥ 3` by Yi, Gill, Kim & Bu (`arXiv:2610.40694v3`, Theorem 1.8 / Corollary 12.3:
  `S_{n - 2}(𝕋^n) = S_1(𝕋^3)`), the discrete top band `(1/4, 1/2]` of `d = 3` across all `n ≥ 4` in
  `TruthMines/LonelyRunnerCodimensionThree/`, and the sharp `n ≥ 7` no-free-coordinate `1/5`
  collapse and `n ≥ 6` top-band stabilization on `(3/10, 1/2]` of `d = 4` in
  `TruthMines/LonelyRunnerCodimensionFour/`.
* **Prior codimension-`5` status**:
  * Coalescing onto a `1`-dimensional slice with at most `6` distinct nonzero speed magnitudes
    (Giri & Kravitz 2026, Lemma 3.3; Yi, Gill, Kim & Bu 2026, Lemma 11.2) together with `LRC(6)`
    (Barajas & Serra 2008) gives only the baseline `ML(U) ≥ 1/7` (`D(U) ≤ 5/14`).
  * Neither Yi, Gill, Kim & Bu (`arXiv:2610.40694v3`, whose Supplement A Theorem A4.1 treats only
    codimension `4` at `n ∈ {6, 7}` below `2/11`, and whose Supplement B Theorem B1.1 treats only
    codimensions `2` and `3`) nor Trakulthongchai (`arXiv:2611.38398v1`) establishes any
    no-free-coordinate `1/6` collapse or dimension-stabilization theorem for codimension `5`.
  * At codimension `d = 5`, the top band above the codimension-`4` ceiling `1/3` is `(1/3, 1/2]`
    (`ML < 1/6`). At `n = 7` (`k = 2`), the `6x`-extended `G_2` subtorus
    `g2SixExtSubtorus = {(x, y, x + y, 2x + y, 3x + y, 3x + 2y, 6x)} + ℤ^7 ⊆ 𝕋^7` is proper with
    no free coordinate and achieves `ML = 3/19 < 1/6` (`D = 13/38 > 1/3`), entering `(1/3, 1/2]`
    analogously to how `g2Subtorus ⊆ 𝕋^6` (`ML = 1/6 < 1/5`, `D = 1/3 > 3/10`) enters `(3/10, 1/2]`
    at `d = 4, n = 6`. Thus `n ≥ 8` is the exact dimension threshold at which no-free-coordinate
    codimension-`5` subtori collapse to `ML(U) ≥ 1/6` (`D(U) ≤ 1/3`).

Because every proper subtorus of codimension `≤ 4` satisfies `ML(U) ≥ 1/6` and `D(U) ≤ 1/3`
(`codim_le_four_loneliness_ge_sixth`, proved self-containedly in `FiveRunners.lean` from `LRC(5)`
via rational maximum-slope coalescing), combining this `1/3` codimension-`4` ceiling with the
external inclusion `acc(S_{n - 5}(𝕋^n)) ⊆ S_{n - 4}(𝕋^n)` of Giri & Kravitz (2026, Theorem 1.3)
implies that `S_{n - 5}(𝕋^n)` has no accumulation points in `(1/3, 1/2]`. This package proves the
sharp `1/6` no-free-coordinate collapse across **all `n ≥ 8`** and stabilizes
`S_{n - 5}(𝕋^n) ∩ (1/3, 1/2]` across **all `n ≥ 7`**.

## Main Verified Results

1. **Codimension `≤ 4` Ceiling `1/3` via Constructive Five-Runner Theorem
   (`FiveRunnersBase.lean`, `FiveRunners.lean`)**:
   * **`lonely_runner_five_nat` & `lonely_runner_le_five_distinct_abs`**: self-contained Lean 4
     proof of the `5`-runner Lonely Runner Theorem (`LRC(5)`, Bohman–Holzman–Kleitman 2001;
     following the inductive proof of Renault, *Discrete Mathematics* 287, 2004, 93–101): for any
     nonzero integers with at most `5` distinct nonzero `|v_j|`, there exists `t ∈ ℝ` with
     `distInt (t * v_j) ≥ 1/6` for all `j`.
   * **`codim_le_four_loneliness_ge_sixth`**: for every `0 < n ≤ k + 4` and every proper
     `k`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n`, `1/6 ≤ subtorusMaxLoneliness U` and
     `subtorusCenterDist U ≤ 1/3`.
2. **Sharp Codimension-Five No-Free-Coordinate Collapse for All `n ≥ 8`
   (`no_free_coord_codim_five_loneliness_ge_sixth` in `CodimensionFiveCollapse.lean`;
   `CodimensionFiveNoFreeCoordSixthThreshold` in `Questions.lean`)**:
   For every `n ≥ 8` and every proper `(n - 5)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n`
   without a free coordinate (`¬ HasFreeCoordinate U`),
   `1/6 ≤ subtorusMaxLoneliness U` and `subtorusCenterDist U ≤ 1/3`.
3. **Two-Sided Sharpness Certificates, Including the `6x`-Extended `G_2` Subtorus on `𝕋^7`
   (`exists_no_free_coord_codim_five_eq_sixth`, `no_free_coord_seven_subtorus_lt_sixth` in
   `CodimensionFiveCollapse.lean`; `subtorusMaxLoneliness_g2SixExtSubtorus` in
   `G2SixExtension.lean`; `CodimensionFiveSixthThresholdTwoSidedSharpness` in `Questions.lean`)**:
   * **Threshold sharpness (`∀ n ≥ 8`)**: for every `n ≥ 8`,
     `U_n = T_{(1, 2, 3, 4, 5)} × H_{(1, …, 1)} ⊆ (ℝ/ℤ)^n` is a proper `(n - 5)`-dimensional
     subtorus without a free coordinate achieving `ML(U_n) = 1/6` and `D(U_n) = 1/3`.
   * **Dimension-cutoff sharpness (`n = 7`)**: at `n = 7`, the `2`-dimensional subtorus
     `g2SixExtSubtorus = {(x, y, x + y, 2x + y, 3x + y, 3x + 2y, 6x)} + ℤ^7 ⊆ (ℝ/ℤ)^7` is proper,
     has no free coordinate, and achieves `ML(g2SixExtSubtorus) = 3/19 < 1/6` and
     `D(g2SixExtSubtorus) = 13/38 > 1/3` (attained at `(x, y) = (9/19, 4/19)`), showing that
     `n ≥ 8` cannot be lowered to `n = 7`.
4. **Unconditional `n ≥ 7` Top-Band Dimension-Stabilization Above `1/3`
   (`codim_five_hasFreeCoordinate_of_centerDist_gt_third`,
   `codim_five_spectrum_stabilizes_above_third` in `CodimensionFiveCollapse.lean`;
   `CodimensionFiveSpectrumStabilizationAboveOneThird` in `Questions.lean`)**:
   Every proper `(n - 5)`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n` (`n ≥ 8`) with `D(U) > 1/3` splits
   off a free coordinate (`HasFreeCoordinate U`), yielding unconditional dimension-stabilization
   across all `n ≥ 7`:
   `∀ n ≥ 7, S_{n - 5}(𝕋^n) ∩ (1/3, 1/2] = S_2(𝕋^7) ∩ (1/3, 1/2]`.

## Proof Architecture (`𝔽_5` Saturated-Kernel & `c ∈ {1..5}` Shift-Scale Decomposition)

Although the target threshold `1/6` has composite denominator `6`, the open `(1/6, 5/6)` good
zone on `ℝ/ℤ` STILL contains the three `5`-torsion coset intervals `[1/5, 2/5)`, `[2/5, 3/5)`,
`[3/5, 4/5)` because `1/5 > 1/6` and `4/5 < 5/6`, while simultaneously `distInt (c / 6) ≥ 1/6`
holds for **all five** multipliers `c ∈ {1, 2, 3, 4, 5}` (an extra `c = 5` degree of freedom not
available for `1/5`). Representing a proper no-free-coordinate `(n - 5)`-subtorus `U ⊆ (ℝ/ℤ)^n`
(`n ≥ 8`, `k = n - 5 ≥ 3`) as `charSubtorus C` for a surjective `C : Fin 5 → Fin n → ℤ` with no
zero column and no `ℚ`-coloop:

1. **Mod-`5` Zero-Column and Mod-`5` Proportional-Column Reductions
   (`exists_sixth_point_of_mod5_zero_col`, `exists_sixth_point_of_mod5_prop_cols` in
   `CodimensionFiveCollapse.lean`)**:
   * If a column of `C` vanishes modulo `5`, aligning a `ℤ`-basis of `ℤ^5` with that column leaves
     codimension `≤ 4` (`codim_le_four_loneliness_ge_sixth` gives `≥ 1/6`) and a single integer hit
     in `[1/4, 3/4]` (`distInt ≥ 1/4 ≥ 1/6`).
   * If two distinct columns `j₁ ≠ j₂` of `C` are proportional modulo `5` (`C · j₂ ≡ μ C · j₁`),
     aligning a `ℤ`-basis of `ℤ^5` with the rank-`r₀` (`r₀ ∈ {1, 2}`) saturated span of those two
     columns projects the remaining `n - 2` columns to codimension `5 - r₀ ≤ 4`, solves the top
     `r₀` equations continuously `(t₁₀, t₂₀)`, and perturbs `(t₁, t₂) = (t₁₀ - μ y₀ / 5, t₂₀ + y₀ / 5)`
     inside `ker_{𝔽_5}` via `zmod5_1d_pair_good` so all `n` coordinates stay `≥ 1/6` from `ℤ`.
   Thus we reduce to `C` having **no mod-`5` zero column and no two mod-`5` proportional columns**.
2. **Saturated Kernel `𝔽_5`-Basis and Weight-`≥ 2` Non-Proportional Remainder Matrix `R`
   (`saturated_kernel_basis_five`, `rat_coord_ne_zero_of_zmod5_repr_ne_zero` in
   `CodimensionFiveCollapse.lean`)**:
   Extracting a `ℤ`-basis `u'` of `ker_ℤ(C)` (`k = n - 5 ≥ 3`), let `s = |Sdiv5|` be the number of
   `5`-divisible columns and choose a `k`-column `𝔽_5`-basis `SB ⊆ Snz`. The remaining
   `m_rem = 5 - s` columns `Srem = Snz \ SB` have `𝔽_5`-coordinate matrix `R : Fin (5 - s) → Fin k → ZMod 5`
   with **no zero row**, **every column of Hamming weight `≥ 2`** (hence `5 - s ≥ 2`, forcing
   `s ∈ {0, 1, 2, 3}`), and **no two proportional columns**; moreover `R i a ≠ 0` implies the exact
   `ℚ`-representation coefficient `K i a ≠ 0`.
3. **Exhaustive Closure Across `s ∈ {0, 1, 2, 3}` (`F5CodimFiveMasks.lean`,
   `F5CodimFiveS1Masks{0,1,2}.lean`, `F5CodimFiveS0.lean`, `F5CodimFiveSolvers.lean`,
   `CodimensionFiveCollapse.lean`)**:
   * **`s = 0, 5 - s = 5` (`f5_s0_codim5_all_k`)**: for every `k ≥ 3`, every `5 × k` matrix over
     `𝔽_5` with no zero row, column weight `≥ 2`, and pairwise non-proportional columns admits
     `y ∈ (𝔽_5^×)^k` with `R y ∈ (𝔽_5^×)^5` (`x = y / 5` has all `n` coordinates in
     `{1/5, 2/5, 3/5, 4/5}`). Proved algebraically by hyperplane intersection bounds (`64 - 3·16 = 16`
     at `k = 3` when a column has weight `≤ 4`, projectively classified all-weight-`5` triples at
     `k = 3`, `4^4 = 256 > 5·48` at `k = 4`, and inductive tail activation for `k ≥ 5`).
   * **`s = 3, 5 - s = 2` (`exists_f5_shift_s3_codim5`)**: `LRC(3)` sets the `3` `5`-divisible
     columns `≥ 1/6` at `m = 1`, and since every column of the `2 × k` matrix `R` has weight `≥ 2`,
     every entry of `R` is nonzero with non-proportional columns (`f5_s3_2x3_ok`).
   * **`s = 2, 5 - s = 3` (`exists_f5_shift_s2_rank1`, `exists_f5_shift_scale_s2_rank2`)**:
     overlapping `A`-columns reduce to `1`-column `LRC(2)` at `m = 1`; disjoint `A`-supports set
     both `5`-divisible speeds to `1/6` and close all `3 × 3` weight-`≥ 2` cores via `c ∈ {1..5}`
     shift-scale certificates (`f5_s2_rank2_3x3_ok`).
   * **`s = 1, 5 - s = 4` (`s1_column_triple_dichotomy`, `exists_f5_shift_scale_s1_mask`, and
     coupled `LRC(5)` / `exists_c_one_to_five_distInt_le_sixth` branches)**: `4 × 3` submatrices
     either pass the `c ∈ {1..5}` `625`-bit shift-scale covering certificates
     (`F5CodimFiveS1Masks{0,1,2}.lean`) or fall into one of two structured algebraic exceptions
     (two rows supported purely on `σ₀`, or three globally proportional `𝔽_5`-rows), both of which
     couple `K i a ≠ 0` with `LRC(5)` or `1 + 1 + 2 = 4 < 5` coset avoidance over `𝔽_5`.

## File Guide

* `FiveRunnersBase.lean` & `FiveRunners.lean`: constructive proof of `LRC(5)` (`lonely_runner_five_nat`,
  `lonely_runner_le_five_distinct_abs`) following Renault (2004) and the codimension-`≤ 4` bound
  `codim_le_four_loneliness_ge_sixth`.
* `G2SixExtension.lean`: exact evaluation `ML(g2SixExtSubtorus) = 3/19 < 1/6`,
  `D(g2SixExtSubtorus) = 13/38 > 1/3` at `n = 7, k = 2`.
* `F5CodimFiveMasks.lean` & `F5CodimFiveS1Masks{0,1,2}.lean`: precompiled `25`-bit, `125`-bit, and
  `625`-bit `𝔽_5` covering certificates for `s ∈ {0, 1, 2, 3}`.
* `F5CodimFiveS0.lean`: `s = 0` (`5 × k`, `k ≥ 3`) nowhere-zero `𝔽_5` non-covering theorem
  `f5_s0_codim5_all_k`.
* `F5CodimFiveSolvers.lean`: `s ∈ {1, 2, 3}` shift and shift-scale solvers over `𝔽_5` and column
  triple dichotomy `s1_column_triple_dichotomy`.
* `CodimensionFiveCollapse.lean`: lattice-basis reductions, `ℚ`/`𝔽_5` saturated-kernel bridge,
  `no_free_coord_codim_five_loneliness_ge_sixth`, two-sided sharpness theorems, and
  `codim_five_spectrum_stabilizes_above_third`.
* `Questions.lean`: top-level summary theorems and open frontier conjectures.

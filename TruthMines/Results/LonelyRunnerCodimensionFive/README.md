# Codimension-Five Lonely Runner Subtorus Spectra: `n ≥ 8` No-Free-Coordinate Collapse and `n ≥ 7` Top-Band Stabilization

Lean 4 formalization of the **codimension-five no-free-coordinate loneliness threshold
(`ML(U) ≥ 1/6`, `D(U) ≤ 1/3` for all `n ≥ 8`, with two-sided sharpness certificates showing `1/6`
is attained for every `n ≥ 8` and fails at `n = 7`)** and **unconditional `n ≥ 7`
dimension-stabilization of the codimension-five Lonely Runner spectrum across `(1/3, 1/2]`** for
**Giri & Kravitz's Subtorus Codimension Problem** (Giri & Kravitz, *Math. Proc. Cambridge Philos.
Soc.* 180(2), 2026, 343–361, Problem 1.6; restated as Conjecture 1.1 in Trakulthongchai,
`arXiv:2611.38398v1`, Nov 2026).

## Mathematical Context and Prior Literature

For a proper connected `k`-dimensional subtorus `U ⊆ 𝕋^n = (ℝ/ℤ)^n`, let
`ML(U) = sup_{x ∈ U} min_{1 ≤ j ≤ n} ‖x_j‖_{ℝ/ℤ}` (`subtorusMaxLoneliness U`) and
`D(U) = inf_{x ∈ U} max_{1 ≤ j ≤ n} |{x_j} - 1/2| = 1/2 - ML(U)` (`subtorusCenterDist U`). The
`k`-th order Lonely Runner spectrum is
`S_k(𝕋^n) = {D(U) : U ⊆ 𝕋^n is a proper k-dimensional connected subtorus}`
(`lonelyRunnerSpectrum k n`), and **Giri & Kravitz's Problem 1.6** asks whether
`S_k(𝕋^n) = S_{k + 1}(𝕋^{n + 1})` holds for all `1 ≤ k ≤ n` (equivalently, whether `S_{n - d}(𝕋^n)`
depends only on the codimension `d = n - k`, which via Giri & Kravitz Theorem 1.4 would imply their
accumulation-point Conjecture 1.5 `acc(S_1(𝕋^n)) = S_1(𝕋^{n - 1})`).

Prior literature and boundaries up to codimension `d ≤ 5`:

* **Codimension `d ∈ {1, 2, 3, 4}`**: `d = 1` was settled by Giri & Kravitz (2026), `d = 2` across
  all `n ≥ 3` by Yi, Gill, Kim & Bu (`arXiv:2610.40694v3`, Dec 2026, Theorem 1.8 / Corollary 12.3:
  `S_{n - 2}(𝕋^n) = S_1(𝕋^3)`), the discrete top band `(1/4, 1/2]` of `d = 3` across all `n ≥ 4` in
  `TruthMines/Results/LonelyRunnerCodimensionThree/`, and the `n ≥ 7` no-free-coordinate `1/5` collapse and
  `n ≥ 6` top-band stabilization on `(3/10, 1/2]` of `d = 4` in
  `TruthMines/Results/LonelyRunnerCodimensionFour/`.
* **Prior codimension-`5` results and open higher-dimensional gaps**:
  * **Baseline `ML(U) ≥ 1/7` (`D(U) ≤ 5/14`) for all `n ≥ 6`**: coalescing onto a `1`-dimensional
    slice with at most `6` distinct nonzero speed magnitudes (Giri & Kravitz 2026, Lemma 3.3; Yi,
    Gill, Kim & Bu 2026, Lemma 11.2) together with `LRC(6)` (Barajas & Serra 2008) gives only the
    coarse lower bound `ML(U) ≥ 1/7` (`D(U) ≤ 5/14`).
  * **Computer-assisted `n = 7` (`k = 2`) classification strictly below `4/25` (Yi, Gill, Kim & Bu,
    `arXiv:2610.40694v3`, Supplement A Theorem A3.1 & Corollary A3.2)**: at ambient dimension
    `n = 7` (`2`-dimensional coordinate-free subtori `W ⊆ 𝕋^7`), Yi, Gill, Kim & Bu enumerated
    repeat-line pairs (`1,468,938,240` pairs) to classify all `2`-subtori of `𝕋^7` with
    `ML(W) < 4/25` (`D(W) > 17/50`) up to signed coordinate permutations into `22` free-coordinate
    products `T_S × 𝕋` together with a unique non-product plane
    `(X, Y) ↦ (Y, 6Y, X - 2Y, X - Y, X, X + Y, 2X - Y)` of loneliness `3/19` (`D = 13/38`, matching
    six-speed products such as `T_{(1, 2, 3, 4, 5, 18)} × 𝕋`). Under the unimodular change of basis
    `(X, Y) = (2x + y, x)` and signed coordinate permutation, this plane is our `n = 7` witness
    `g2SixExtSubtorus = {(x, y, x + y, 2x + y, 3x + y, 3x + 2y, 6x)} + ℤ^7 ⊆ 𝕋^7` (cf. also
    Bonfioli, `doi:10.5281/zenodo.24357912`, Section 7 Conjecture 6 on `G_2` plus one form at
    `n = 7`). In particular, Theorem A3.1 already implies the partial `n = 7` to `n = 6` equality
    `S_2(𝕋^7) ∩ (17/50, 1/2] = S_1(𝕋^6) ∩ (17/50, 1/2]`, while leaving the sub-band
    `4/25 ≤ ML(W) < 1/6` (`1/3 < D(W) ≤ 17/50`) open at `n = 7`.
  * **Higher dimensions `n ≥ 8` (`k = n - 5 ≥ 3`)**: Supplement A Theorem A4.1 of Yi, Gill, Kim &
    Bu treats `3`-subtori of `𝕋^7` (`d = 4`) below `2/11`, and Supplement B Theorem B1.1 treats
    general ambient dimensions only for codimensions `d ∈ {2, 3}`. Neither Yi, Gill, Kim & Bu
    (`arXiv:2610.40694v3`) nor Trakulthongchai (`arXiv:2611.38398v1`) proves a `1/6`
    no-free-coordinate collapse or free-coordinate splitting theorem for `(n - 5)`-dimensional
    subtori of `𝕋^n` in any dimension `n ≥ 8` (`3`-subtori of `𝕋^8`, `4`-subtori of `𝕋^9`, and all
    higher `n`), or stabilizes `S_{n - 5}(𝕋^n)` across `n ≥ 7` on `(1/3, 1/2]`.

Because every proper subtorus of codimension `≤ 4` satisfies `ML(U) ≥ 1/6` and `D(U) ≤ 1/3`
(`codim_le_four_loneliness_ge_sixth`, proved self-containedly in `FiveRunners.lean` from `LRC(5)`
via rational maximum-slope coalescing), combining this `1/3` codimension-`4` ceiling with the
external inclusion `acc(S_{n - 5}(𝕋^n)) ⊆ S_{n - 4}(𝕋^n)` of Giri & Kravitz (2026, Theorem 1.4)
implies that `S_{n - 5}(𝕋^n)` has no accumulation points in `(1/3, 1/2]`. This package establishes
the `1/6` no-free-coordinate bound unconditionally across **all `n ≥ 8`**, re-verifies the `n = 7`
cutoff failure `ML(g2SixExtSubtorus) = 3/19 < 1/6` in the Lean kernel with
zero external computer enumeration, and stabilizes `S_{n - 5}(𝕋^n) ∩ (1/3, 1/2]` across
**all `n ≥ 7`**.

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
2. **Codimension-Five No-Free-Coordinate `1/6` Collapse for All `n ≥ 8`
   (`no_free_coord_codim_five_loneliness_ge_sixth` in `CodimensionFiveCollapse.lean`;
   `CodimensionFiveNoFreeCoordSixthThreshold` in `Questions.lean`)**:
   For every `n ≥ 8` and every proper `(n - 5)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n`
   without a free coordinate (`¬ HasFreeCoordinate U`),
   `1/6 ≤ subtorusMaxLoneliness U` and `subtorusCenterDist U ≤ 1/3`.
3. **Two-Sided Sharpness Certificates for `1/6` and the `n ≥ 8` Dimension Cutoff
   (`exists_no_free_coord_codim_five_eq_sixth`, `no_free_coord_seven_subtorus_lt_sixth` in
   `CodimensionFiveCollapse.lean`; `subtorusMaxLoneliness_g2SixExtSubtorus` in `G2SixExtension.lean`;
   `CodimensionFiveSixthThresholdTwoSidedSharpness` in `Questions.lean`)**:
   * **Threshold attainment (`∀ n ≥ 8`)**: for every `n ≥ 8`,
     `U_n = T_{(1, 2, 3, 4, 5)} × H_{(1, …, 1)} ⊆ (ℝ/ℤ)^n` is a proper `(n - 5)`-dimensional
     subtorus without a free coordinate achieving `ML(U_n) = 1/6` and `D(U_n) = 1/3`.
   * **Cutoff failure at `n = 7`**: at `n = 7`, the `2`-dimensional subtorus
     `g2SixExtSubtorus = {(x, y, x + y, 2x + y, 3x + y, 3x + 2y, 6x)} + ℤ^7 ⊆ (ℝ/ℤ)^7` (re-proving
     in Lean the exceptional `n = 7` plane of Yi, Gill, Kim & Bu, Supplement A Theorem A3.1) is
     proper, has no free coordinate, and achieves `ML(g2SixExtSubtorus) = 3/19 < 1/6` and
     `D(g2SixExtSubtorus) = 13/38 > 1/3` (attained at `(x, y) = (9/19, 4/19)`). Here sharpness of
     the `n ≥ 8` dimension cutoff means specifically that the `ML(U) ≥ 1/6` bound fails at `n = 7`.
4. **Unconditional `n ≥ 7` Top-Band Dimension-Stabilization Above `1/3`
   (`codim_five_hasFreeCoordinate_of_centerDist_gt_third`,
   `codim_five_spectrum_stabilizes_above_third` in `CodimensionFiveCollapse.lean`;
   `CodimensionFiveSpectrumStabilizationAboveOneThird` in `Questions.lean`)**:
   Every proper `(n - 5)`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n` (`n ≥ 8`) with `D(U) > 1/3` splits
   off a free coordinate (`HasFreeCoordinate U`), settling Giri & Kravitz Problem 1.6 restricted to
   `(1/3, 1/2]` across all `n ≥ 7`:
   `∀ n ≥ 7, S_{n - 5}(𝕋^n) ∩ (1/3, 1/2] = S_2(𝕋^7) ∩ (1/3, 1/2]`.

## Proof Architecture (`𝔽_5` Saturated-Kernel & `c ∈ {1..5}` Shift-Scale Decomposition)

Although the target threshold `1/6` has composite denominator `6`, the open `(1/6, 5/6)` good
zone on `ℝ/ℤ` contains the three `5`-torsion coset intervals `[1/5, 2/5)`, `[2/5, 3/5)`,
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
   * **`s = 0, 5 - s = 5` (`f5_s0_codim5_all_k` in `F5CodimFiveS0.lean`)**: for every `k ≥ 3`,
     every `5 × k` matrix over `𝔽_5` with no zero row, column weight `≥ 2`, and pairwise
     non-proportional columns admits `y ∈ (𝔽_5^×)^k` with `R y ∈ (𝔽_5^×)^5` (`x = y / 5` has all
     `n` coordinates in `{1/5, 2/5, 3/5, 4/5}`). When a column `a₀` has weight `2` or `3`
     (`f5_s0_case_le_three`), at most `3` rows vanish on `a₀`; `exists_nz_vec_avoiding_le_three`
     selects `y' ∈ (𝔽_5^×)^{k - 1}` on the remaining `k - 1` coordinates avoiding those `≤ 3`
     rows, leaving at most `3 < 4` forbidden values in `𝔽_5^×` for `y(a₀)`. When every column has
     weight `≥ 4` and some column `a₀` has weight `4` (`f5_s0_case_eq_four`), the unique row `i₀`
     with `R i₀ a₀ = 0` restricts to a nonzero form `L₀` on the remaining `k - 1` coordinates; if
     no solution `y ∈ (𝔽_5^×)^k` existed, then for every `v ∈ (𝔽_5^×)^{k - 1}` with `L₀ · v ≠ 0`
     the four normalized forms `S_i · v` (`i ≠ i₀`) would have to exhaust `𝔽_5^× = {1, 2, 3, 4}`,
     forcing each `S_i` and each difference `S_{i₁} - S_{i₂}` either to have support size `1` or
     to be proportional to `L₀` (`f5_hyperplane_subset_nz`), which contradicts all column weights
     being `≥ 4` and columns being pairwise non-proportional.
     When every entry of `R` is nonzero (`f5_s0_case_eq_five`), `zeroSlice_card_all_nz` gives exact
     hyperplane zero-slice counts `|B_i| = (4^k - 4) / 5` for odd `k ≥ 3` (closing immediately by
     `5 ∑ |B_i| = 5 (4^k - 4) < 5 · 4^k`) and `|B_i| = (4^k + 4) / 5` for even `k ≥ 4` (e.g.
     `|B_i| = 52`, `5 · 52 = 260 > 256` at `k = 4`); for even `k ≥ 4`, non-proportional columns
     rule out all-pairs `(1, k - 1)`-splits (`hex_not_split`), producing a pair `i₁ ≠ i₂` with
     `|B_{i₁} ∩ B_{i₂}| ≥ 2 · 4^{k - 3}` (`≥ 8` at `k = 4`) so inclusion–exclusion gives
     `|⋃_{i=0}^4 B_i| ≤ (4^k + 4) - 2 · 4^{k - 3} < 4^k` (`260 - 8 = 252 < 256` at `k = 4`).
   * **`s = 3, 5 - s = 2` (`exists_f5_shift_s3_codim5` in `F5CodimFiveSolvers.lean`)**: `LRC(3)`
     sets the `3` `5`-divisible columns `≥ 1/6` at `m = 1`, and since every column of the `2 × k`
     matrix `R` has weight `≥ 2`, every entry of `R` is nonzero with non-proportional columns;
     fixing the remaining `k - 3` tail coordinates to `1` reduces directly to the `2 × 3`
     shift solver `f5_s3_3x3x3_ok` in `F5CodimFiveSolvers.lean` (while `f5_2x2_box_ok` serves the
     `2 × 2` shift blocks inside `s = 2` and `s = 1`).
   * **`s = 2, 5 - s = 3` (`exists_f5_shift_s2_rank1`, `exists_f5_shift_scale_s2_rank2` in
     `F5CodimFiveSolvers.lean`)**: overlapping `A`-columns reduce to `1`-column `LRC(2)` at
     `m = 1`; disjoint `A`-supports set both `5`-divisible speeds to `1/6` and close all `3 × 3`
     weight-`≥ 2` cores via the `c ∈ {1..5}` `125`-bit shift-scale certificates
     `f5_s2_ok_{00,01,02,11,12,22}` (`F5CodimFiveMasks.lean`).
   * **`s = 1, 5 - s = 4` (`s1_column_triple_dichotomy`, `exists_f5_shift_scale_s1_mask`, and
     coupled `LRC(5)` / `exists_c_one_to_five_distInt_le_sixth` branches)**: given the coordinate
     `σ₀ ∈ Fin k` supporting the unique `5`-divisible column, `s1_column_triple_dichotomy`
     (`F5CodimFiveSolvers.lean`) proves the existence of two additional columns `σ₁, σ₂ ∈ Fin k`
     (`σ₀, σ₁, σ₂` pairwise distinct) such that either `(σ₀, σ₁, σ₂)` is an `s = 1` mask-good
     triple (`IsS1MaskGoodTriple R σ₀ σ₁ σ₂`, closed via the `c ∈ {1..5}` `625`-bit shift-scale
     covering certificates in `F5CodimFiveS1Masks{0,1,2}.lean`) or one of two structured algebraic
     alternatives holds (two rows of `R` vanishing on `{σ₁, σ₂}` and nonzero on `σ₀` while the
     other two rows are nowhere zero on `{σ₁, σ₂}`, or three rows of `R` globally proportional
     across all `k` columns with the fourth row non-proportional to them on `{σ₁, σ₂}`), both of
     which couple `K i a ≠ 0` with `LRC(5)` or `1 + 1 + 2 = 4 < 5` coset avoidance over `𝔽_5`.

## File Guide

* `FiveRunnersBase.lean` & `FiveRunners.lean`: constructive proof of `LRC(5)` (`lonely_runner_five_nat`,
  `lonely_runner_le_five_distinct_abs`) following Renault (2004) and the codimension-`≤ 4` bound
  `codim_le_four_loneliness_ge_sixth`.
* `G2SixExtension.lean`: kernel-checked evaluations `ML(g2SixExtSubtorus) = 3/19 < 1/6` and
  `D(g2SixExtSubtorus) = 13/38 > 1/3` at `n = 7, k = 2`.
* `F5CodimFiveMasks.lean` & `F5CodimFiveS1Masks{0,1,2}.lean`: precompiled `125`-bit
  (`f5_s2_ok_{00,01,02,11,12,22}`) and `625`-bit (`f5_s1_codim5_caseB_ok`) `𝔽_5` covering
  certificates for `s ∈ {1, 2}`.
* `F5CodimFiveS0.lean`: `s = 0` (`5 × k`, `k ≥ 3`) nowhere-zero `𝔽_5` non-covering theorem
  `f5_s0_codim5_all_k`.
* `F5CodimFiveSolvers.lean`: `s ∈ {1, 2, 3}` shift and shift-scale solvers over `𝔽_5`
  (`f5_s3_3x3x3_ok`, `exists_f5_shift_s3_codim5`, `exists_f5_shift_s2_rank1`,
  `exists_f5_shift_scale_s2_rank2`, `s1_column_triple_dichotomy`, `exists_f5_shift_scale_s1_mask`).
* `CodimensionFiveCollapse.lean`: lattice-basis reductions, `ℚ`/`𝔽_5` saturated-kernel bridge,
  `no_free_coord_codim_five_loneliness_ge_sixth`, two-sided sharpness theorems, and
  `codim_five_spectrum_stabilizes_above_third`.
* `Questions.lean`: top-level summary theorems and open frontier conjectures.

## References

* V. Giri and N. Kravitz (2026), *The structure of Lonely Runner spectra*, Mathematical Proceedings
  of the Cambridge Philosophical Society 180(2), 343–361
  (https://doi.org/10.1017/s0305004125101497; preprint `arXiv:2304.01462`), Theorems 1.3–1.4,
  Conjecture 1.5, Problem 1.6, and Lemma 3.3.
* T. Trakulthongchai (2026), *Arithmetic structure of Lonely Runner spectra*, `arXiv:2611.38398v1`
  (https://arxiv.org/abs/2611.38398; https://doi.org/10.48550/arxiv.2611.38398), Conjecture 1.1.
* H. Yi, K. Gill, R. Kim, and B. Bu (2026), *Barely lonely runners: four to seven speeds and short
  odd relations*, `arXiv:2610.40694v3` (https://arxiv.org/abs/2610.40694;
  https://doi.org/10.48550/arxiv.2610.40694; 4th author Bryan Bu added in `v3`, Dec 2026, while
  `v1` OpenAlex metadata lists Yi, Gill & Kim), Theorem 1.8 / Corollary 12.3, Lemma 11.2,
  Supplement A Theorems A3.1 & A4.1, and Supplement B Theorem B1.1.
* V. Bonfioli (2026), *Critical two-dimensional subtori of the torus: root systems, repeat lines,
  and torsion points*, Zenodo (https://doi.org/10.5281/zenodo.24357912), Section 7, Conjecture 6.
* J. Renault (2004), *View-obstruction: a shorter proof for 6 lonely runners*, Discrete Mathematics
  287(1–3), 93–101 (https://doi.org/10.1016/j.disc.2004.06.008); T. Bohman, R. Holzman, and
  D. Kleitman (2001), *Six lonely runners*, Electronic Journal of Combinatorics 8(2), R3.
* J. Barajas and O. Serra (2008), *The lonely runner with seven runners*, Electronic Journal of
  Combinatorics 15(1), R48.

## Result Package Layout

This package follows the `TruthMines/Results/LonelyRunnerCodimensionFive/` specification/proof split:
[`Statement.lean`](Statement.lean) declares the public `Claim.*` propositions and supporting definitions, and [`Solution.lean`](Solution.lean) proves them with standard Lean kernel axioms only.

- `TruthMines.Results.LonelyRunnerCodimensionFive.Claim.codimensionFiveNoFreeCoordSixthThreshold` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerCodimensionFive.codimensionFiveNoFreeCoordSixthThreshold`)
- `TruthMines.Results.LonelyRunnerCodimensionFive.Claim.codimensionFiveSixthThresholdTwoSidedSharpness` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerCodimensionFive.codimensionFiveSixthThresholdTwoSidedSharpness`)
- `TruthMines.Results.LonelyRunnerCodimensionFive.Claim.codimensionFiveSpectrumStabilizationAboveOneThird` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerCodimensionFive.codimensionFiveSpectrumStabilizationAboveOneThird`)

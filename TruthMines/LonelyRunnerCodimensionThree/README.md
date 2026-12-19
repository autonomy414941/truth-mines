# Codimension-Three Lonely Runner Subtorus Spectra: Complete `n ≥ 4` Top-Band Stabilization and `𝕋^5` Sub-Quarter Classification

Lean 4 formalization of higher-dimensional Lonely Runner view-obstruction spectra
`S_k(𝕋^n)` (`lonelyRunnerSpectrum k n`), complete classification of proper no-free-coordinate
`2`-dimensional subtori of `𝕋^5` with maximum loneliness `< 1/4` (settling the subtorus
formulation of **Bonfioli's Conjecture 6** at `n = 5` with `4`-divisibility of the fifth form and
an exact closed-form loneliness formula), and **unconditional `n ≥ 4` codimension-three
dimension-stabilization across the entire discrete top band `(1/4, 1/2]`** for **Giri & Kravitz's
Subtorus Codimension Problem** (Giri & Kravitz, *Math. Proc. Cambridge Philos. Soc.* 180(2), 2026,
343–361, Theorems 1.3–1.4, Conjecture 1.5 & Problem 1.6; restated as Conjecture 1.1 in
Trakulthongchai, `arXiv:2611.38398v1`, Nov 2026).

## Mathematical Context and Prior Literature

For a closed subset `U ⊆ 𝕋^n = (ℝ/ℤ)^n`, let
`D(U) = inf_{x ∈ U} max_{1 ≤ j ≤ n} |{x_j} - 1/2|` (`subtorusCenterDist U`) denote its `L^∞`
distance to `(1/2, …, 1/2)`, and `ML(U) = sup_{x ∈ U} min_{1 ≤ j ≤ n} ‖x_j‖_{ℝ/ℤ}`
(`subtorusMaxLoneliness U`) denote its maximum simultaneous loneliness, related on compact subtori
by `D(U) = 1/2 - ML(U)` (`subtorusCenterDist_eq_half_sub_maxLoneliness`). A connected
`k`-dimensional subtorus `U ⊆ 𝕋^n` is *proper* (`IsProperSubtorus U`, also called
*coordinate-free* when `k ≥ 1`) if it is not contained in any single coordinate hyperplane
`x_j ≡ 0 (mod 1)`. The `k`-th order Lonely Runner spectrum is
`S_k(𝕋^n) = {D(U) : U ⊆ 𝕋^n is a proper k-dimensional connected subtorus}`.

In the classical case `k = 1`, `S_1(𝕋^n)` is the `n`-runner view-obstruction spectrum, and the
Wills–Goddyn Lonely Runner Conjecture asserts `S_1(𝕋^n) ⊆ [0, 1/2 - 1/(n + 1)]`. Giri & Kravitz
(2026, Theorems 1.3–1.4) proved `acc(S_k(𝕋^n)) ⊆ S_{k + 1}(𝕋^n)` and
`S_1(𝕋^{n - 1}) ⊆ acc(S_1(𝕋^n)) ⊆ S_2(𝕋^n)`, posing:

* **Giri & Kravitz Problem 1.6 / Trakulthongchai Conjecture 1.1**: Does `S_k(𝕋^n) = S_{k + 1}(𝕋^{n + 1})`
  hold for all `1 ≤ k ≤ n` (equivalently, does `S_{n - d}(𝕋^n)` depend only on the codimension
  `d = n - k`), which in particular implies Giri & Kravitz Conjecture 1.5
  (`acc(S_1(𝕋^n)) = S_1(𝕋^{n - 1})`)?

Prior literature and boundaries:

* **Codimension `d = 1` and `d = 2` (prior work, settled)**: `d = 1` was settled by Giri & Kravitz
  (2026, `S_{n - 1}(𝕋^n) = {0} ∪ {1 / (4s + 2) : s ≥ 1}`), and `d = 2` was settled across all
  `n ≥ 3` by Yi, Gill, Kim & Bu (`arXiv:2610.40694v3`, Dec 2026, Theorem 1.8 / Theorem 12.1 /
  Corollary 12.3: `S_{n - 2}(𝕋^n) = S_1(𝕋^3)`).
* **Codimension `d = 3` for `ML < 3/13` (`D > 7/26`, prior work by Yi–Gill–Kim–Bu)**:
  In `arXiv:2610.40694v3`, Theorem 1.7 / Theorem 11.7 classified `2`-dimensional coordinate-free
  subtori of `𝕋^5` with `ML < 2/9` (`D > 5/18`) via covolume enumeration (`g5enum2`,
  `65,989,492,206` vectors), and **Supplement B, Theorem B1.1(2) (pp. 138–141)** extended the
  classification across `n = d + 3 ≥ 4` in the range `ML(S) < 3/13` (`D(S) > 7/26`) to
  `T_u × 𝕋^{d - 1}` for seven quadruples `u` (`ML(u) ∈ {1/5, 2/9, 5/22}`) together with
  `P × 𝕋^{d - 2}` (`d ≥ 2`, `ML(P) = 2/9`, `D(P) = 5/18`,
  `P = {(y, 4y, x, x - y, x - 2y) : x, y ∈ 𝕋} ⊆ 𝕋^5`) via collision-sum enumeration
  (`higher_tori.py`, `560` rank-`3` sums of `P`). Thus
  `S_{n - 3}(𝕋^n) ∩ (7/26, 1/2] = S_1(𝕋^4) ∩ (7/26, 1/2]` was previously known.
* **`B_2` Root-Torus Extensions on `𝕋^5` (Bonfioli, Section 7, Conjecture 6)**:
  V. Bonfioli (*Critical two-dimensional subtori of the torus: root systems, repeat lines, and
  torsion points*, `doi:10.5281/zenodo.24357912`, Nov 2026, Section 7, Conjecture 6) conjectured
  from bounded-box searches that any list `ℱ` of `n` integer forms in `d ≥ 3` proportionality
  classes with `M(ℱ) < 1 / (n - 1)` reduces to one of the root tori `A_2, B_2, G_2` (`n = 3, 4, 6`)
  or one of these with a single further nonzero form adjoined (`n = 4, 5, 7`). (Literally over
  `GL_2(ℤ)` on non-saturated form lists, composing `ℱ_{B_2}` with `diag(2, 1)` gives
  `((2, 0), (0, 1), (2, 1), (2, 2), (8, -4))` with `d = 5`, `M = 5/21 < 1/4`, and only two primitive
  forms; passing to the generated connected subtorus `U ⊆ 𝕋^5` — equivalently `GL_2(ℚ)`
  reparametrization to a saturated `ℤ`-basis — gives the natural geometric formulation settled at
  `n = 5` below.)
* **Obstructions in `3/13 ≤ ML < 1/4` (`1/4 < D ≤ 7/26`)**:
  1. Infinitely many `1`-dimensional quadruples `T_{(1, 2, 3, 4k)}` (`ML = k / (4k + 1) → 1/4`)
     and `T_{V(x, y)}` (`ML = m / (4m + 2) → 1/4`) accumulate toward `1/4`, preventing finite
     covolume or collision-sum enumeration from reaching `1/4`.
  2. Unlike `n ≥ 6` (where every proper no-free-coordinate `(n - 3)`-subtorus has `ML ≥ 1/4`), at
     `n = 5` **infinitely many** genuinely `2`-dimensional proper no-free-coordinate subtori
     `U_{a, b}` accumulate to `1/4` from below, while Remark 13.7 of Yi–Gill–Kim–Bu shows that
     disconnected `2`-dimensional closed subgroups of `𝕋^5` can even take non-four-runner values
     such as `D = 2/7 ∈ (1/4, 7/26]` (`ML = 3/14`).

Because `S_{n - 2}(𝕋^n) ⊆ [0, 1/4]` (`codim_le_two_loneliness_ge_quarter`) and
`acc(S_{n - 3}(𝕋^n)) ⊆ S_{n - 2}(𝕋^n)`, `(1/4, 1/2]` is the full discrete top band of
`S_{n - 3}(𝕋^n)` above its first accumulation ceiling `1/4`. This package completely resolves
`(1/4, 1/2]` across **all dimensions `n ≥ 4`** with zero external computer enumeration.

## Main Verified Results

1. **Sharp Codimension-Three No-Free-Coordinate Threshold for `n ≥ 6` and Two-Sided Sharpness
   (`no_free_coord_codim_three_loneliness_ge_quarter`,
   `exists_no_free_coord_codim_three_eq_quarter`, `no_free_coord_five_subtorus_eq_two_ninths`,
   `codim_three_spectrum_stabilizes_above_quarter`)**:
   * For every `n ≥ 6` and every proper `(n - 3)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n`
     without a free coordinate, `ML(U) ≥ 1/4` (`D(U) ≤ 1/4`), attained for every `n ≥ 6` by
     `T_{(1, 2, 3)} × H_{(1, …, 1)}`.
   * At `n = 5`, `U₅ = {(X, Y, X + Y, X + 2Y, 4Y)} ⊆ (ℝ/ℤ)^5` (a signed coordinate permutation of
     `P`) is proper with no free coordinate and achieves `ML(U₅) = 2/9 < 1/4`, `D(U₅) = 5/18 > 1/4`
     (certified by an `8`-branch hyperplane cover over `ℝ` and rational witness
     `(X, Y) = (2/9, 5/9)`).
   * Consequently, `∀ n ≥ 5, S_{n - 3}(𝕋^n) ∩ (1/4, 1/2] = S_2(𝕋^5) ∩ (1/4, 1/2]`.
2. **Sharp One-Shifted Three-Runner Theorem at Threshold `1/4`
   (`one_shifted_three_runner_quarter_iff`, `one_shifted_three_runner_rat_iff`,
   `not_exists_one_shifted_quarter_of_four_mul` in `OneShiftedThreeRunners.lean`)**:
   For coprime positive integers `v₀, v₁, v₂ : ℤ` (`1 ≤ v₀, v₁, v₂`,
   `Int.gcd ((Int.gcd v₀ v₁ : ℤ)) v₂ = 1`) and any real shift `θ ∈ ℝ`, there exists `t ∈ ℝ`
   satisfying `distInt (v₀ t) ≥ 1/4`, `distInt (v₁ t) ≥ 1/4`, and `distInt (v₂ t + θ) ≥ 1/4`
   **if and only if** `(v₀, v₁, v₂, θ)` does not belong to the exceptional locus
   `v₂ = 1`, `{v₀, v₁} = {1, 4m}` (`m ≥ 1`, equivalently `4 ∣ v₁` or `4 ∣ v₀`), and
   `distInt (θ - 1/2) < 1 / (16m)`.
3. **Exact Closed-Form Loneliness and Value Range of the Infinite `B_2`-Extension Family
   `U_{a, b} ⊆ 𝕋^5` (`subtorusMaxLoneliness_b2ExtSubtorus`, `exists_b2ExtIndex_eq`,
   `subtorusMaxLoneliness_b2Ext_set_eq` in `OneShiftedThreeRunners.lean`)**:
   For every `(a, b) ∈ ℤ^2 \ {(0, 0)}`, let
   `U_{a, b} = {(X, Y, X + Y, X + 2Y, 4(a X + b Y))} + ℤ^5` (`b2ExtSubtorus a b`) and
   `s(a, b) = max(|3a - 2b|, |3a - b|, |a + b|, |2b - a|) ≥ 2` (`b2ExtIndex a b`). Then:
   `ML(U_{a, b}) = s(a, b) / (4 s(a, b) + 1) = ML(T_{(1, 2, 3, 4 s(a, b))})`,
   `D(U_{a, b}) = 1/2 - s(a, b) / (4 s(a, b) + 1) ∈ S_1(𝕋^4)`, and `b2ExtIndex` surjects onto all
   integers `k ≥ 2` (`subtorusMaxLoneliness_b2Ext_set_eq`).
4. **Complete Classification of `2`-Dimensional Subtori of `𝕋^5` Below `1/4` — Settling the
   Subtorus Formulation of Bonfioli's Conjecture 6 at `n = 5` (`fiveFormDichotomy_all` in
   `FiveTorusStabilization.lean`; `fiveForm_loneliness_ge_quarter_or_b2Ext`,
   `five_no_free_coord_below_quarter_eq_b2Ext` in `TopBandStabilization.lean`)**:
   Every proper no-free-coordinate `2`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^5` with
   `ML(U) < 1/4` is a signed coordinate permutation (`IsSignedCoordPerm`) of `b2ExtSubtorus a b`
   for some `(a, b) ∈ ℤ^2 \ {(0, 0)}`. Combining `five_no_free_coord_below_quarter_eq_b2Ext` with
   `subtorusMaxLoneliness_b2Ext_set_eq` shows that in a saturated generator basis of `U`, the fifth
   linear form adjoined to `ℱ_{B_2}` is unconditionally divisible by `4` across the entire `< 1/4`
   regime, and the set of sub-quarter maximum loneliness values achieved by proper
   no-free-coordinate `2`-dimensional subtori of `𝕋^5` is exactly `{k / (4k + 1) : k ≥ 2}`.
5. **Full `n ≥ 4` Top-Band Dimension-Stabilization of Codimension-Three Lonely Runner Spectra
   (`five_subtorus_spectrum_above_quarter_eq_four`,
   `codim_three_spectrum_stabilizes_above_quarter_from_four` in `TopBandStabilization.lean`;
   `FiveTorusSpectrumStabilizationAboveQuarter`, `FullCodimensionThreeTopBandStabilization` in
   `Questions.lean`)**:
   Because every `U_{a, b}` has `D(U_{a, b}) ∈ S_1(𝕋^4)` and every free-coordinate `2`-dimensional
   subtorus of `𝕋^5` projects to a proper `1`-dimensional subtorus of `𝕋^4`,
   `S_2(𝕋^5) ∩ (1/4, 1/2] = S_1(𝕋^4) ∩ (1/4, 1/2]`. Combining with `n ≥ 5` stabilization yields
   unconditionally:
   `∀ n ≥ 4, S_{n - 3}(𝕋^n) ∩ (1/4, 1/2] = S_1(𝕋^4) ∩ (1/4, 1/2]`.

## Proof Architecture

### Part I: `n ≥ 6` Collapse (`CodimensionThreeCollapse.lean`)

Representing a proper no-free-coordinate `(n - 3)`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n` (`n ≥ 6`) as
`charSubtorus C = {x ∈ ℝ^n : C x ∈ ℤ^3}` for a surjective `C : Fin 3 → Fin n → ℤ` with no zero
column and no unit vector `e_j` in its `ℚ`-row span:

* **Basis-aligned projection dichotomy (`dichotomy_along_basis`)**: Along any `ℤ`-basis `bM` of
  `ℤ^3`, projecting `m` columns onto rows `1, 2` either produces a `≥ 1/4` point by
  `codim_le_two_loneliness_ge_quarter` or isolates a column via a functional `lam` vanishing on
  `bM 0`. This immediately eliminates imprimitive columns (`|g| ≥ 2`), `ℚ`-proportional columns,
  and (for `n ≥ 6`, where `m = n - 2 ≥ 4` leaves `≥ 2` columns in `ker lamp ∩ ker lamm`) any pair
  of columns congruent modulo `2`.
* **Distinct nonzero `(ℤ/2ℤ)^3` columns (`n = 6, 7`)**: At `n = 7`, `(1/2, …, 1/2)` lies in
  `charSubtorus C`. At `n = 6` (`exists_zmod4_kernel_of_six_distinct_mod2`), inverting a `3 × 3`
  mod-`2` basis `B` over `ℤ/4ℤ` (`B⁻¹ = (det B) • adj B`) and choosing `u : Fin 3 → ZMod 4` with one
  entry `2` and two entries in `{1, 3}` ensures all `3` coordinates of `R u` are nonzero modulo `4`
  (`1, 2, or 3` in `ZMod 4`), giving a `4`-torsion kernel point with all `6` coordinates in
  `{1/4, 1/2, 3/4}`.

### Part II: `n = 5` Sub-Quarter Classification and `n = 5 → n = 4` Stabilization

At `n = 5`, two new phenomena arise and are resolved completely:

1. **Five distinct nonzero `(ℤ/2ℤ)^3` columns (`exists_zmod4_kernel_of_five_distinct_mod2` in
   `TopBandStabilization.lean`)**:
   Omitting `2` nonzero vectors from `(ℤ/2ℤ)^3 \ {0}` leaves `5 > 3` vectors, which still contain a
   `3 × 3` basis `B` with `det B ≡ 1 (mod 2)` (`exists_det_one_of_omitted_pair`). After inverting
   `B` over `ℤ/4ℤ`, the `2` remaining columns have distinct mod-`2` reductions of Hamming weight
   `≥ 2`, so at least one has weight `2` (`exists_pivot_two_v4`). Assigning weight `2` or `{1, 3}`
   makes all `3` coordinates of `R u` nonzero modulo `4`, yielding `ML(charSubtorus C) ≥ 1/4`.
2. **Mod-`2` collision reduction to the `5`-form family (`charMatrix_five_dichotomy`
   in `TopBandStabilization.lean`)**:
   When `j₁ ≠ j₂` satisfy `C · j₁ ≡ C · j₂ (mod 2)` (`m = 3` remaining columns) and neither
   diagonal lift immediately achieves `≥ 1/4`, the isolating functionals `lamp` and `lamm` isolate
   distinct remaining columns (`ip ≠ im`, else `lamp - lamm` would violate `hnot_unit`), leaving a
   unique fifth column `iq` and transforming `charSubtorus C` by a coordinate permutation into
   `fiveFormSubtorus α β cu cw = {((w - u)/2, (w + u)/2, α u, β w, c_u u + c_w w)} + ℤ^5` with
   `α, β ∈ ℚ \ {0}` and `(c_u, c_w) ∈ ℚ^2 \ {(0, 0)}`.
3. **One-shifted three-runner engine and master `5`-form dichotomy (`OneShiftedThreeRunners.lean`,
   `FiveTorusStabilization.lean`)**:
   After sign and swap reductions (`fiveFormDichotomy_of_neg_u`, `fiveFormDichotomy_of_neg_w`,
   `fiveFormDichotomy_of_swap`) to `α > 0`, `β > 0`, `fiveFormDichotomy_all` combines diamond-box
   segment sweeping (`exists_witness_of_diamond_segment`) and the rational one-shifted three-runner
   theorem (`one_shifted_three_runner_rat`) across three cases:
   * **Case A (`c_u = 0 ∨ c_w = 0`, `fiveFormDichotomy_of_zero_coeff`)**: When one fifth-form
     coefficient vanishes, sweeping along `(u, w)` achieves `≥ 1/4` everywhere except on the two
     `B_2`-equivalent families `F3a`: `(4m, 1, 1, 0)` (`fiveForm_b2Ext_F3a`) and `F4`:
     `(2m, 1/2, 1/2, 0)` (`fiveForm_b2Ext_F4`), `m ≥ 1` (and their `u ↔ w` swaps).
   * **Case B (`c_u ≠ 0`, `c_w ≠ 0`, `2α ∉ ℤ ∨ 2β ∉ ℤ`, `fiveFormDichotomy_caseB`)**: When at
     least one of `α, β` is not a half-integer, integer multiples modulo `1` place `(α u, β w)`
     inside `[1/4, 3/4]^2` with enough diamond-segment width (`exists_int_mul_hit_avoiding_half`
     and `one_shifted_three_runner_rat`) to achieve `≥ 1/4` unconditionally with zero exceptions.
   * **Case C (`c_u ≠ 0`, `c_w ≠ 0`, `α = A/2`, `β = B/2` with integers `A, B ≥ 1`,
     `fiveFormDichotomy_caseC`)**: On the half-integer slope lattice, parity and one-shifted
     three-runner obstructions isolate the remaining `B_2`-equivalent families `F1`:
     `(1, 1, 2p, 2q)` with `2 ∣ (p + q)` (`fiveForm_b2Ext_F1`), `F2`: `(1/2, 1/2, 2p, 2q)`
     (`fiveForm_b2Ext_F2`), and `F3b`: `(1, 4m, 3/2, 1/2)` (`fiveForm_b2Ext_F3b`, and its swap),
     with bounded half-integer pairs `(A, B)` closed by the pure `Bool` + kernel `decide`
     certificates `boxAllOk_true` (`900` tuples) and `a2b2Mod8Ok_true` (`8 × 8` mod-`8` pairs).
4. **Exact closed-form `ML(U_{a, b}) = s(a, b) / (4 s(a, b) + 1)` (`OneShiftedThreeRunners.lean`)**:
   Evaluating `U_{a, b}` along the `1`-dimensional slice `(X, Y) = (t, -3t)` embeds
   `T_{(1, 2, 3, 4(3b - a))} ⊆ U_{a, b}` (and its `4` `B_2` Weyl-group symmetries realizing the `4`
   branches of `s(a, b)`), giving `ML(U_{a, b}) ≥ s(a, b) / (4 s(a, b) + 1)`. Conversely, on the
   fundamental `B_2` simplex `(x, y) ∈ [0, 1)^2` with first four forms `≥ s / (4s + 1)`, the four
   connected chambers (`C_1, C_2, C_3, C_4`) each have diameter small enough that `4(a x + b y)` is
   strictly trapped inside a single open integer interval `(k - 1 + s/(4s + 1), k - s/(4s + 1))`
   except at a boundary corner where one of the first four forms equals `s / (4s + 1)`, proving the
   matching upper bound `ML(U_{a, b}) ≤ s(a, b) / (4 s(a, b) + 1)`.

## Module Layout

| File | Contents |
| --- | --- |
| `ThreeRunners.lean` | Torus distance arithmetic, `lonely_runner_two_nat`, `lonely_runner_three_nat`, and `lonely_runner_le_three_distinct_abs` (`≤ 3` distinct nonzero `natAbs` speeds achieve loneliness `≥ 1 / 4`) |
| `SubtorusSpectra.lean` | Higher-dimensional subtorus spectra `lonelyRunnerSpectrum k n`, compactness attainment, `D(U) = 1 / 2 - ML(U)`, Smith normal form character duality, rational maximum-slope coalescing (`codim_le_two_coalescing`), and `codim_le_two_loneliness_ge_quarter` |
| `CodimensionThreeCollapse.lean` | Basis-aligned projection dichotomy (`dichotomy_along_basis`), `n = 6, 7` `(ℤ/2ℤ)^3` / `(ℤ/4ℤ)^3` kernel construction, `no_free_coord_codim_three_loneliness_ge_quarter`, two-sided sharpness certificates, free-coordinate splitting, and `n ≥ 5` stabilization |
| `OneShiftedThreeRunners.lean` | `b2ExtSubtorus a b` & `b2ExtIndex a b`, exact closed-form `subtorusMaxLoneliness_b2ExtSubtorus` & `subtorusMaxLoneliness_b2Ext_set_eq` (`{k / (4k + 1) : k ≥ 2}`), and sharp biconditional one-shifted three-runner theorems (`one_shifted_three_runner_quarter_iff`, `one_shifted_three_runner_rat_iff`) |
| `FiveTorusStabilization.lean` | Signed coordinate permutation invariance (`IsSignedCoordPerm`), `B_2`-extension equivalences (`F1, F2, F3a, F3b, F4`), diamond-box segment reductions, and master rational five-form dichotomy (`fiveFormDichotomy_all`) |
| `TopBandStabilization.lean` | `n = 5` `5`-column `(ℤ/4ℤ)^3` kernel (`exists_zmod4_kernel_of_five_distinct_mod2`), `n = 5` sub-quarter classification (`five_no_free_coord_below_quarter_eq_b2Ext`), `five_subtorus_spectrum_above_quarter_eq_four`, and `codim_three_spectrum_stabilizes_above_quarter_from_four` |
| `FourRunnerRealization.lean` | `0 ∈ S_1(𝕋^4)`, `S_1(𝕋^m) ⊆ S_1(𝕋^{m+1})`, `3 × n` character-zonotope duality (`charSubtorus_zonotope_duality`), and sublattice kernel-line realizations (`three_column_zonotope_realization`, `four_column_zonotope_realization`) |
| `AccumulationPoints.lean` | Pure Lean 4 proofs of the two one-dimensional spectrum accumulation inclusions from Giri & Kravitz Theorems 1.3 & 1.4 (`lonelyRunnerSpectrum_one_pred_subset_accPt` for `S_1(𝕋^{n-1}) ⊆ acc(S_1(𝕋^n))` and `accPt_lonelyRunnerSpectrum_one_subset_two` / `accPt_lonelyRunnerSpectrum_one_five_subset_two` for `acc(S_1(𝕋^n)) ⊆ S_2(𝕋^n)`) |
| `ZonotopeContact3D.lean` | `3`D active-facet normal form (`exists_active_facet_normal_form_3d`), `2`D Carathéodory box decomposition (`caratheodory_box_2d`), and `2`-tangential parallelogram tile inclusion (`exists_two_tangential_tile_3d`) |
| `FourColumnCompression.lean` | `4`-column sublattice compression algebra, closed-form `Γ`-coset unit parametrization (`gamma_unit_parametrization`), `Z_1 ∩ Γ` realization (`lonelyRunnerSpectrum_one_four_of_mem_Z1_gamma`), and `two_factor_subset_sum_obstruction` |
| `TwoDivisorRealization.lean` | Unimodular subset-sum & two-factor codimension-`3` realization (`two_factor_codim3_realization_of_abs_det_eq_one`) and four-runner two-divisor contact theorem (`four_runner_two_divisor_spectrum_mem`, `four_runner_two_divisor_spectrum_mem_of_contact`, generalizing Yi–Gill–Kim–Bu Lemma 12.6) |
| `ContactReduction.lean` | Universal `k = 1` odd-modulus base case (`one_div_two_mul_odd_mem_lonelyRunnerSpectrum_one_four`), primitive `2`D tangential Hermite normal form (`exists_primitive_hnf_two_tangential_tile_3d`), `tileMatrix3D_std_contact_bounds`, `contact_vector_primitive_3d`, and pinch-slice divisibility (`dvd_transverse_of_pinch_slice`) |
| `Questions.lean` | Top-level settled summary propositions (`Theorems 1–5`), target full-spectrum main conjectures (`CodimensionThreeSubtorusSpectrumConjecture`, `FiveRunnerAccumulationPointConjecture`, connected via `fiveRunnerAccumulationPointConjecture_of_codimensionThree`), and general-`n` open frontier conjectures |
| `FullSpectrumStabilization.lean` | Explicit `1 / 4 ∈ S_1(𝕋^4)` (`T_{(1, 2, 3, 3)}`), universal `k = 2` realization (`two_div_two_mul_even_mem_lonelyRunnerSpectrum_one_four`), reverse inclusion `S_1(𝕋^4) ⊆ S_{n-3}(𝕋^n)`, simultaneous-pinch quadrant antitonicity (`fourColCompression_std_simultaneous_pinch_antitone`), switched unimodular surjective `4`-column realization (`unimodular_switched_fourCol_surjective_realization`), and master full-spectrum induction wrapper (`codimensionThreeSubtorusSpectrumConjecture_of_hnfTileBridge`) |

### Disconnected Subgroup vs. Connected Subtorus Obstruction Examples

* **Above `1 / 4` (Yi–Gill–Kim–Bu `arXiv:2610.40694v3`, Remark 13.7)**: `N = 14, kp = 3, k = 8`,
  contact pair `Q = (2, 3)` (`ML = 3 / 14`, `D = 2 / 7 ∉ S_1(𝕋^4)`), realized by the `2`-component
  disconnected subgroup `⟨(1/8, 1/8, 0, 1/4)⟩ + T_{(1, -3, -4, -2)} ⊂ 𝕋^4`; its admissible
  `4`-column transverse splits `A ∈ {6, 7, 8}` cannot partition `14` with coprime column sum (`(6, 8)`
  has `gcd = 2`, `(7, 7)` has `gcd = 7`).
* **Below `1 / 4` disconnected subgroup obstructions (`D ∈ (0, 1 / 4)`)**: `N = 35, kp = 9, k = 17,
  Q = (13, 14)` (`ML = 9 / 35`, `D = 17 / 70 ∉ S_1(𝕋^4)`) is realized by the index-`5` non-surjective
  `3 × 4` character matrix `[[5, 30, 0, 0], [2, 11, 1, 0], [2, 12, 0, 1]]` (`t* = (17, 6, 7)`),
  whose admissible `4`-column splits `A ∈ {5, 30}` are all multiples of `5` (similarly `ML = 59 / 171,
  Q = (19, 36)` forces `9 ∣ A`; `ML = 61 / 176, Q = (42, 68)` forces `A = 88`; `ML = 61 / 180,
  Q = (40, 78)` forces `A = 90`), ruled out for connected subtori by `Function.Surjective (intMatVec C₂)`.
* **Connected `ds > 1` & multi-prime switched-facet examples**: `C₅ = [[1, 1, 18, 0, 0],
  [0, 0, 3, 1, 1], [-1, 0, 1, 0, 4]]` (`N = 20, kp = 7, k = 6, ds = 4`, `t* = (6, 1, 0)`,
  `ML = 7 / 20 ∈ V_4 \ V_3`) and `C₅ = [[8, 85, 111, 0, 0], [1, 10, 13, 1, 0], [2, 19, 25, 0, 1]]`
  (`N = 204, kp = 73, k = 58`, `t* = (58, 7, 13)`) have empty same-facet `Z_1 ∩ Γ` and realize
  `k / (2 * N) ∈ S_1(𝕋^4)` via unimodular switched `4`-column matrices (`T_{(1, 4, 7, 19)}` and
  `T_{(25, 179, 12, 31)}` / `T_{(95, 109, 4, 5)}`).

## References

* V. Giri and N. Kravitz (2026), *The structure of Lonely Runner spectra*, Mathematical Proceedings
  of the Cambridge Philosophical Society 180(2), 343–361
  (https://doi.org/10.1017/s0305004125101497; preprint `arXiv:2304.01462`), Theorems 1.3–1.4,
  Conjecture 1.5, and Problem 1.6.
* T. Trakulthongchai (2026), *Arithmetic structure of Lonely Runner spectra*, `arXiv:2611.38398v1`
  (https://arxiv.org/abs/2611.38398; https://doi.org/10.48550/arxiv.2611.38398), Conjecture 1.1.
* V. Jain and N. Kravitz (2026), *Relative Lonely Runner spectra*, Combinatorial Theory 6(1)
  (https://doi.org/10.5070/c66165688; preprint `arXiv:2411.12684`), Theorem 1.3.
* H. Yi, K. Gill, R. Kim, and B. Bu (2026), *Barely lonely runners: four to seven speeds and short
  odd relations*, `arXiv:2610.40694v3` (https://arxiv.org/abs/2610.40694;
  https://doi.org/10.48550/arxiv.2610.40694), Theorem 1.7 / 11.7, Theorem 1.8 / 12.1 / Corollary
  12.3, Remark 13.7, and Supplement B Theorem B1.1 (pp. 138–141).
* V. Bonfioli (2026), *Critical two-dimensional subtori of the torus: root systems, repeat lines,
  and torsion points*, Zenodo (https://doi.org/10.5281/zenodo.24357912;
  https://github.com/ElVec1o/lonely-runner-root-torus), Section 7, Conjecture 6.
* F. Cordella (2026), *Odd denominators in the Lonely Runner spectrum for six speeds*,
  `arXiv:2609.03444v2` (https://arxiv.org/abs/2609.03444), Theorem 3.8.
* S. Schubr (2026), *Lonely runners on a prescribed time interval: a uniform local gap, the exact
  three-runner law and the shifted three-runner spectrum*, Zenodo
  (https://doi.org/10.5281/zenodo.24690918).
* J. M. Wills (1967), *Zwei Sätze über inhomogene diophantische Approximation von
  Irrationalzahlen*, Monatshefte für Mathematik 71, 263–269; W. Bienia, L. Goddyn, P. Gvozdjak,
  A. Sebő, and M. Tarsi (1998), *Flows, view obstructions, and the lonely runner problem*,
  J. Combin. Theory Ser. B 72, 1–9.

# Codimension-Four Lonely Runner Subtorus Spectra: Sharp `n ≥ 7` No-Free-Coordinate Collapse and `n ≥ 6` Top-Band Stabilization

Lean 4 formalization of the **sharp codimension-four no-free-coordinate loneliness threshold
(`ML(U) ≥ 1/5`, `D(U) ≤ 3/10` for all `n ≥ 7`, with two-sided sharpness certificates)** and
**unconditional `n ≥ 6` dimension-stabilization of the codimension-four Lonely Runner spectrum
across `(3/10, 1/2]`** for **Giri & Kravitz's Subtorus Codimension Problem** (Giri & Kravitz,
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

Prior literature and boundaries at codimension `d ≤ 4`:

* **Codimension `d ∈ {1, 2, 3}`**: `d = 1` was settled by Giri & Kravitz (2026), `d = 2` was
  settled across all `n ≥ 3` by Yi, Gill, Kim & Bu (`arXiv:2610.40694v3`, Theorem 1.8 / Corollary
  12.3: `S_{n - 2}(𝕋^n) = S_1(𝕋^3)`), and the discrete top band `(1/4, 1/2]` of `d = 3` was settled
  across all `n ≥ 4` in `TruthMines/LonelyRunnerCodimensionThree/`
  (`codim_three_spectrum_stabilizes_above_quarter_from_four`:
  `∀ n ≥ 4, S_{n - 3}(𝕋^n) ∩ (1/4, 1/2] = S_1(𝕋^4) ∩ (1/4, 1/2]`). The general codimension-`≤ 3`
  ceiling `S_{n - 3}(𝕋^n) ⊆ [0, 3/10]` (`ML(U) ≥ 1/5`) via coalescing and `LRC(4)` is proved in
  `FourRunners.lean` in this package.
* **Prior codimension-`4` results**:
  * **Baseline `ML(U) ≥ 1/6` (`D(U) ≤ 1/3`) for all `n ≥ 5`**: coalescing onto a `1`-dimensional
    slice with at most `5` distinct nonzero speed magnitudes (Giri & Kravitz 2026, Lemma 3.3; Yi,
    Gill, Kim & Bu 2026, Lemma 11.2) together with `LRC(5)` yields `ML(U) ≥ 1/6` for every proper
    codimension-`4` subtorus `U ⊆ 𝕋^n`.
  * **Computer-assisted classification strictly below `2/11` at `n ∈ {6, 7}` (Yi, Gill, Kim & Bu,
    `arXiv:2610.40694v3`, Supplement A Theorem A4.1)**: by enumerating collision subtori at `n = 6`
    (`2`D subtori of `𝕋^6`) and `n = 7` (`3`D subtori of `𝕋^7`) strictly below threshold `2/11`
    (`D > 7/22`), Yi, Gill, Kim & Bu showed that up to signed coordinate permutations:
    1. the only proper `2`-dimensional subtori of `𝕋^6` with `ML < 2/11` are the two
       free-coordinate products `U_A = T_{(1,2,3,4,5)} × 𝕋`, `U_B = T_{(1,3,4,5,9)} × 𝕋` and the
       unique no-free-coordinate class `U_C` (the `G_2` root subtorus, `ML = 1/6`, `D = 1/3`; cf.
       also V. Bonfioli, `doi:10.5281/zenodo.24357912`), and
    2. the only proper `3`-dimensional subtori of `𝕋^7` with `ML < 2/11` are `U_A × 𝕋`, `U_B × 𝕋`,
       and `U_C × 𝕋` (in particular, no proper `3`-dimensional subtorus of `𝕋^7` without a free
       coordinate has `ML < 2/11`).
    (Supplement B Theorem B1.1 of the same paper classifies all-dimension subtori only for
    codimensions `2` and `3`, with no codimension-`4` statement.)
  Two major gaps remained open for the **sharp `1/5` no-free-coordinate threshold** (`ML(U) ≥ 1/5`,
  `D(U) ≤ 3/10`) and top-band stabilization on `(3/10, 1/2]` at codimension `d = 4`:
  * **The sub-fifth band `2/11 ≤ ML(U) < 1/5` (`3/10 < D(U) ≤ 7/22`) at `n = 7`**: Theorem A4.1
    only reaches `ML < 2/11` (`D > 7/22`), leaving the band `[2/11, 1/5)` open at `n = 7`.
  * **All dimensions `n ≥ 8`**: beyond the general `ML(U) ≥ 1/6` coalescing bound, no `ML(U) ≥ 1/5`
    bound or free-coordinate splitting theorem was previously proved for proper `(n - 4)`-dimensional
    subtori of `𝕋^n` (`n ≥ 8`).

Because every proper subtorus of codimension `≤ 3` satisfies `ML(U) ≥ 1/5` and `D(U) ≤ 3/10`
(`codim_le_three_loneliness_ge_fifth`, proved in `FourRunners.lean` from `LRC(4)` via rational
maximum-slope coalescing), combining this `3/10` codimension-`3` ceiling with the external inclusion
`acc(S_{n - 4}(𝕋^n)) ⊆ S_{n - 3}(𝕋^n)` of Giri & Kravitz (2026, Theorem 1.3) implies that
`S_{n - 4}(𝕋^n)` has no accumulation points in `(3/10, 1/2]`. This package closes both gaps above
completely across **all `n ≥ 7`** (and stabilizes `S_{n - 4}(𝕋^n) ∩ (3/10, 1/2]` across
**all `n ≥ 6`**) with zero external computer enumeration.

## Main Verified Results

1. **Codimension `≤ 3` Ceiling `3/10` via Constructive Four-Runner Theorem (`FourRunners.lean`)**:
   * **`lonely_runner_four_nat` & `lonely_runner_le_four_distinct_abs`**: self-contained proof of
     the `4`-runner Lonely Runner Theorem (`LRC(4)`, Bienia–Goddyn–Gvozdjak–Sebő–Tarsi 1998): for
     any nonzero integers with at most `4` distinct nonzero `|v_j|`, there exists `t ∈ ℝ` with
     `distInt (t * v_j) ≥ 1/5` for all `j`.
   * **`codim_le_d_coalescing` & `codim_le_three_loneliness_ge_fifth`**: for every `0 < n ≤ k + 3`
     and every proper `k`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n`, rational maximum-slope coalescing
     reduces `U` to a `1`-dimensional slice with `≤ 4` distinct nonzero speed magnitudes, proving
     `1/5 ≤ subtorusMaxLoneliness U` and `subtorusCenterDist U ≤ 3/10` (hence
     `S_k(𝕋^n) ⊆ [0, 3/10]` whenever `n - k ≤ 3`).
2. **Sharp Codimension-Four No-Free-Coordinate Collapse for All `n ≥ 7`
   (`no_free_coord_codim_four_loneliness_ge_fifth` in `CodimensionFourCollapse.lean`;
   `CodimensionFourNoFreeCoordFifthThreshold` in `Questions.lean`)**:
   For every `n ≥ 7` and every proper `(n - 4)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n`
   without a free coordinate (`¬ HasFreeCoordinate U`),
   `1/5 ≤ subtorusMaxLoneliness U` and `subtorusCenterDist U ≤ 3/10`.
   In particular, **no** `3`-dimensional proper no-free-coordinate subtorus of `𝕋^7` can achieve
   `ML < 1/5`.
3. **Two-Sided Sharpness Certificates, Including the `G_2` Root Subtorus on `𝕋^6`
   (`exists_no_free_coord_codim_four_eq_fifth` in `CodimensionFourCollapse.lean`;
   `subtorusMaxLoneliness_g2Subtorus`, `no_free_coord_six_subtorus_eq_one_sixth` in
   `F5KernelAndG2.lean`; `CodimensionFourFifthThresholdTwoSidedSharpness` in `Questions.lean`)**:
   * **Threshold sharpness (`∀ n ≥ 7`)**: for every `n ≥ 7`,
     `U_n = T_{(1, 2, 3, 4)} × H_{(1, …, 1)} ⊆ (ℝ/ℤ)^n` is a proper `(n - 4)`-dimensional subtorus
     without a free coordinate achieving `ML(U_n) = 1/5` and `D(U_n) = 3/10`.
   * **Dimension-cutoff sharpness (`n = 6`)**: at `n = 6`, the `2`-dimensional `G_2` root subtorus
     `g2Subtorus = {(x, y, x + y, 2x + y, 3x + y, 3x + 2y)} + ℤ^6 ⊆ (ℝ/ℤ)^6` is proper, has no
     free coordinate, and achieves `ML(g2Subtorus) = 1/6 < 1/5` and `D(g2Subtorus) = 1/3 > 3/10`
     (re-verifying the known `G_2` evaluation of Bonfioli 2026 / Yi, Gill, Kim & Bu 2026 as the
     `n = 6` sharpness witness showing `n ≥ 7` cannot be lowered).
4. **Unconditional `n ≥ 6` Top-Band Dimension-Stabilization Above `3/10`
   (`codim_four_hasFreeCoordinate_of_centerDist_gt_three_tenths`,
   `codim_four_spectrum_stabilizes_above_three_tenths` in `CodimensionFourCollapse.lean`;
   `CodimensionFourSpectrumStabilizationAboveThreeTenths` in `Questions.lean`)**:
   Every proper `(n - 4)`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n` (`n ≥ 7`) with `D(U) > 3/10` splits
   off a free coordinate (`HasFreeCoordinate U`), yielding unconditional dimension-stabilization
   across all `n ≥ 6`:
   `∀ n ≥ 6, S_{n - 4}(𝕋^n) ∩ (3/10, 1/2] = S_2(𝕋^6) ∩ (3/10, 1/2]`.

## Proof Architecture (`𝔽_5` Saturated-Kernel & Shift-Scale Decomposition)

Unlike codimension `3` (where `2`-torsion / `4`-torsion modulo `2` suffices because `1/4` has
denominator `4`), the threshold `1/5` has prime denominator `5`. Representing a proper
no-free-coordinate `(n - 4)`-subtorus `U ⊆ (ℝ/ℤ)^n` (`n ≥ 7`, `k = n - 4 ≥ 3`) as
`charSubtorus C = {x ∈ ℝ^n : C x ∈ ℤ^4}` for a surjective `C : Fin 4 → Fin n → ℤ` with no zero
column and no `ℚ`-coloop:

1. **Mod-`5` Zero-Column Elimination (`exists_fifth_point_of_mod5_zero_col` in
   `CodimensionFourCollapse.lean`)**:
   If any column `j₀` of `C` vanishes modulo `5`, aligning a `ℤ`-basis `bM` of `ℤ^4` with `C · j₀`
   gives `C · j₀ = g • bM 0` with `5 ∣ g`, hence `|g| ≥ 5`. Projecting the remaining `n - 1`
   columns onto rows `1, 2, 3` (`codim ≤ 3`) either yields a `≥ 1/5` lift via
   `codim_le_three_loneliness_ge_fifth` (since `[1/4, 3/4]` has width `1/2 ≥ 1/5 ≥ 1/|g|`, so an
   integer `m₀` places `(m₀ - θ)/g ∈ [1/4, 3/4]`, where `distInt ≥ 1/4 ≥ 1/5`) or produces a
   `ℚ`-coloop contradicting properness. Thus every column of `C` is nonzero modulo `5`.
2. **Saturated Integer Kernel Basis and `𝔽_5`-Coloop Count `s ∈ {0, 1, 2, 3}`
   (`saturated_kernel_basis_four` in `CodimensionFourCollapse.lean`;
   `loneliness_ge_fifth_of_no_f5_coloop` in `F5KernelAndG2.lean`)**:
   Extracting a `ℤ`-basis `u' : Fin k → Fin n → ℤ` of the saturated kernel `ker_ℤ(C)` (`k = n - 4 ≥ 3`)
   gives an `𝔽_5`-row-full matrix `col5 : Fin n → (Fin k → ZMod 5)`. Let
   `Sdiv5 = {j : col5 j = 0}` be the set of `5`-divisible kernel columns (`𝔽_5`-coloops of `C`),
   with `s = |Sdiv5|`.
   * **`s = 0` (`loneliness_ge_fifth_of_no_f5_coloop`)**: When surjective `C : Fin 4 → Fin n → ℤ`
     has no `𝔽_5`-coloop and `n ≥ 7`, an inductive combinatorial linear-algebra theorem over `𝔽_5`
     (`exists_f5_nonzero_vec_of_no_zero_row_col`, `exists_f5_nowhere_zero_kernel_of_no_coloop`)
     constructs a nowhere-zero `𝔽_5`-kernel vector `y ∈ (𝔽_5^×)^n` with `C y ≡ 0 (mod 5)`, lifting
     directly to a point `x = y / 5 ∈ charSubtorus C` with every coordinate in
     `{1/5, 2/5, 3/5, 4/5}`.
   * **`1 ≤ s ≤ 3`**: The non-`5`-divisible columns `Snz` still span `𝔽_5^k`. Selecting a `k`-column
     `𝔽_5`-basis `SB ⊆ Snz` (`P : Fin k → Fin k → ℤ`, invertible over `𝔽_5` and therefore bijective
     over `ℚ` and `ℝ` by `bijective_rat_transpose_of_zmod5_li` without determinants) leaves
     `m_rem = n - k - s = 4 - s ∈ {3, 2, 1}` remainder columns `Srem = Snz \ SB` whose `𝔽_5`-expansion
     matrix `R : Fin m_rem → Fin k → ZMod 5` has **no zero row** (since `Srem ⊆ Snz`) and **no zero
     column** (else `C` would have a mod-`5` zero column).
3. **Coupled Continuous + `5`-Torsion Perturbation `θ = m θ₀ + w / 5` (`F5Masks.lean`,
   `F5ShiftScale.lean`, `CodimensionFourCollapse.lean`)**:
   Writing `u' r (ιD d) = 5 v'_{r, d}` on `Sdiv5`, `x = θᵀ u'` evaluates modulo `1` to:
   * `5 m (A ψ)_d` on the `s` `5`-divisible columns `Sdiv5` (independent of the `5`-torsion shift
     `y = P w mod 5` because `5 (w / 5) ∈ ℤ`),
   * `m ψ_a + y_a / 5` on the `k` basis columns `SB`, and
   * `m β_i + (R y)_i / 5` on the `4 - s` remainder columns `Srem`.
   Each pair `(s, 4 - s)` is then closed unconditionally:
   * **`s = 3, 4 - s = 1` (`exists_psi_for_s3` + `exists_f5_shift_s3`)**: `LRC(3)` chooses `ψ`
     supported on `3` basis indices so `distInt (5 (A ψ)_d) ≥ 1/4 ≥ 1/5` (`d = 0, 1, 2`), and for the
     single nowhere-zero `𝔽_5`-row `R_0`, `3 × 3 × 3 = 27` (`3 + 3 > 5` Sumset / Cauchy–Davenport
     pigeonhole) finds `y ∈ 𝔽_5^k` making all `k + 1` non-`5`-divisible coordinates `≥ 1/5`.
   * **`s = 2, 4 - s = 2` (`exists_psi_for_s2` + `exists_f5_shift_s2`)**: `LRC(2)` chooses `ψ`
     supported on `2` basis indices (`≥ 1/3 ≥ 1/5`), and `k ≥ 3` gives a third inactive column
     (`4` nonzero choices in `𝔽_5^×`) that decouples `2 × 2` blocks via `4 + 3 > 5` or closes a
     coupled `2 × 3` submatrix via the kernel-checked `25`-bit covering certificate `f5_s2_2x3_ok`.
   * **`s = 1, 4 - s = 3` (`exists_f5_shift_scale_s1`)**: Setting `ψ = γ₀ e_{σ₀}` with
     `5 A_{0, σ₀} γ₀ = 1/5` satisfies `distInt (m / 5) ≥ 1/5` for **every** multiplier
     `m ∈ {1, 2, 3, 4}`. Combining multiplier freedom `m ∈ {1, 2, 3, 4}` with the `3 × k` no-zero-row,
     no-zero-column `𝔽_5` matrix `R` (via `exists_two_cosets_mod5`,
     `exists_mod5_shift_scale_three_reals`, and the precompiled `125`-bit covering certificates
     `f5_s1_caseA_ok_{0,1,2}` and `f5_s1_caseB_ok_{0,1,2}`) simultaneously places all `n` coordinates
     at distance `≥ 1/5` from `ℤ`.

## Module Layout

| File | Contents |
| --- | --- |
| `F5KernelAndG2.lean` | `2`D `G_2` root subtorus `g2Subtorus ⊆ 𝕋^6` (`ML = 1/6`, `D = 1/3`, `n = 6` sharpness witness) and `s = 0` nowhere-zero `𝔽_5`-kernel theorem (`loneliness_ge_fifth_of_no_f5_coloop` for all `n ≥ 7`) |
| `FourRunners.lean` | Multiplicative mod-`5` shift-scale engine (`exists_two_cosets_mod5`, `exists_mod5_shift_scale_three_reals`), self-contained `4`-runner Lonely Runner Theorem (`lonely_runner_four_nat`), rational maximum-slope coalescing (`codim_le_d_coalescing`), and `codim_le_three_loneliness_ge_fifth` |
| `F5Masks.lean` | Precompiled pure-`Nat`/`Bool` `25`-bit and `125`-bit `𝔽_5` covering certificates (`f5_2x2_box_ok`, `f5_s2_2x3_ok`, `f5_s1_caseA_ok_{0,1,2}`, `f5_s1_caseB_ok_{0,1,2}`) verified by kernel `decide` |
| `F5ShiftScale.lean` | Finite-field `𝔽_5` shift and shift-scale covering theorems for `s = 3` (`exists_f5_shift_s3`), `s = 2` (`exists_f5_shift_s2`), and `s = 1` (`exists_f5_shift_scale_s1`) |
| `CodimensionFourCollapse.lean` | `Fin 4` lattice-basis alignment, mod-`5` zero-column reduction, determinant-free `𝔽_5 → ℚ` transpose bijectivity (`bijective_rat_transpose_of_zmod5_li`), saturated `ker_ℤ(C)` decomposition, `no_free_coord_codim_four_loneliness_ge_fifth` (`∀ n ≥ 7`), sharpness (`exists_no_free_coord_codim_four_eq_fifth`), and `n ≥ 6` top-band stabilization (`codim_four_spectrum_stabilizes_above_three_tenths`) |
| `Questions.lean` | Top-level settled summary propositions (`Theorems 1–3`) and open frontier conjectures (`SixTorusSpectrumStabilizationAboveThreeTenthsConjecture`, `CodimensionFourSubtorusSpectrumConjecture`) |

## References

* V. Giri and N. Kravitz (2026), *The structure of Lonely Runner spectra*, Mathematical Proceedings
  of the Cambridge Philosophical Society 180(2), 343–361
  (https://doi.org/10.1017/s0305004125101497; preprint `arXiv:2304.01462`), Theorems 1.3–1.4,
  Conjecture 1.5, Problem 1.6, and Lemma 3.3.
* T. Trakulthongchai (2026), *Arithmetic structure of Lonely Runner spectra*, `arXiv:2611.38398v1`
  (https://arxiv.org/abs/2611.38398; https://doi.org/10.48550/arxiv.2611.38398), Conjecture 1.1.
* H. Yi, K. Gill, R. Kim, and B. Bu (2026), *Barely lonely runners: four to seven speeds and short
  odd relations*, `arXiv:2610.40694v3` (https://arxiv.org/abs/2610.40694;
  https://doi.org/10.48550/arxiv.2610.40694), Theorem 1.8 / Corollary 12.3, Lemma 11.2, and
  Supplement A Theorem A4.1.
* V. Bonfioli (2026), *Critical two-dimensional subtori of the torus: root systems, repeat lines,
  and torsion points*, Zenodo (https://doi.org/10.5281/zenodo.24357912;
  https://github.com/ElVec1o/lonely-runner-root-torus), Theorem 1 and Section 7, Conjecture 6.
* V. Jain and N. Kravitz (2026), *Relative Lonely Runner spectra*, Combinatorial Theory 6(1)
  (https://doi.org/10.5070/c66165688; preprint `arXiv:2411.12684`).
* W. Bienia, L. Goddyn, P. Gvozdjak, A. Sebő, and M. Tarsi (1998), *Flows, view obstructions, and
  the lonely runner*, J. Combin. Theory Ser. B 72(1), 1–9
  (https://doi.org/10.1006/jctb.1997.1770).

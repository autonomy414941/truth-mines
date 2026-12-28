# Codimension-Four Lonely Runner Subtorus Spectra: Complete `𝕋^6` Classification Below `1/5`, Sharp `n ≥ 7` Collapse, and Full `n ≥ 5` Top-Band Stabilization

Lean 4 formalization of:

1. **Complete classification of proper `2`-dimensional subtori of `𝕋^6 = (ℝ/ℤ)^6` with maximum loneliness strictly below `1/5` (`D(U) > 3/10`)** — settling the corrected subtorus (`GL_2(ℚ)`) formulation of **Vico Bonfioli's Section 8 Conjecture (`conj:gap`, Conjecture 19) at `n = 6`** (`doi:10.5281/zenodo.24357912`, Nov 2026, Section 8, Conjecture 19) and closing the **`[2/11, 1/5)` gap (`3/10 < D(U) ≤ 7/22`) on `𝕋^6`** left open by **Yi, Gill, Kim & Bu** (`arXiv:2610.40694v3`, Dec 2026, Supplement A Theorem A4.1);
2. **Sharp codimension-four no-free-coordinate loneliness threshold (`ML(U) ≥ 1/5`, `D(U) ≤ 3/10` for all `n ≥ 7`, with two-sided sharpness certificates)**; and
3. **Unconditional `n = 6` to `n = 5` and resulting `n ≥ 5` dimension-stabilization of the codimension-four Lonely Runner spectrum across `(3/10, 1/2]`** (`S_2(𝕋^6) ∩ (3/10, 1/2] = S_1(𝕋^5) ∩ (3/10, 1/2]`, yielding `∀ n ≥ 5, S_{n - 4}(𝕋^n) ∩ (3/10, 1/2] = S_1(𝕋^5) ∩ (3/10, 1/2]` together with the `n ≥ 6` reduction and the tautological `n = 5` identity) for **Giri & Kravitz's Subtorus Codimension Problem** (Giri & Kravitz, *Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, 343–361, Theorems 1.3–1.4, Conjecture 1.5 & Problem 1.6; restated as Conjecture 1.1 in Trakulthongchai, `arXiv:2611.38398v1`, Nov 2026).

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

Prior literature and open boundaries at codimension `d ≤ 4`:

* **Codimension `d ∈ {1, 2, 3}`**: `d = 1` was settled by Giri & Kravitz (2026), `d = 2` was
  settled across all `n ≥ 3` by Yi, Gill, Kim & Bu (`arXiv:2610.40694v3`, Theorem 1.8 / Corollary
  12.3: `S_{n - 2}(𝕋^n) = S_1(𝕋^3)`), and the discrete top band `(1/4, 1/2]` of `d = 3` was settled
  across all `n ≥ 4` in `TruthMines/Results/LonelyRunnerCodimensionThree/`
  (`codim_three_spectrum_stabilizes_above_quarter_from_four`:
  `∀ n ≥ 4, S_{n - 3}(𝕋^n) ∩ (1/4, 1/2] = S_1(𝕋^4) ∩ (1/4, 1/2]`). The general codimension-`≤ 3`
  ceiling `S_{n - 3}(𝕋^n) ⊆ [0, 3/10]` (`ML(U) ≥ 1/5`) via coalescing and `LRC(4)` is proved in
  `FourRunners.lean` in this package.
* **Prior codimension-`4` results**:
  * **Baseline `ML(U) ≥ 1/6` (`D(U) ≤ 1/3`) for all `n ≥ 5`**: coalescing onto a `1`-dimensional
    slice with at most `5` distinct nonzero speed magnitudes (Giri & Kravitz 2026, Lemma 3.3; Yi,
    Gill, Kim & Bu 2026, Lemma 11.2) together with `LRC(5)` yields `ML(U) ≥ 1/6` for every proper
    codimension-`4` subtorus `U ⊆ 𝕋^n` (and Cordella, `arXiv:2609.03444v2`, Theorem 3.7, evaluated
    `ML(U_C) = 1/6` on the `G_2` torus `U_C ⊆ 𝕋^6` while analyzing six-speed accumulation families).
  * **Classification strictly below `2/11` at `n ∈ {6, 7}` (Yi, Gill, Kim & Bu,
    `arXiv:2610.40694v3`, Supplement A Theorem A4.1) and Bonfioli's Conjecture 19
    (`doi:10.5281/zenodo.24357912`, Section 8, Conjecture 19)**: by enumerating collision subtori at
    `n = 6` (`2`D subtori of `𝕋^6`) and `n = 7` (`3`D subtori of `𝕋^7`) strictly below threshold
    `2/11` (`D > 7/22`), Yi, Gill, Kim & Bu showed that up to signed coordinate permutations:
    1. the only proper `2`-dimensional subtori of `𝕋^6` with `ML < 2/11` are the two
       free-coordinate products `U_A = T_{(1,2,3,4,5)} × 𝕋`, `U_B = T_{(1,3,4,5,9)} × 𝕋` and the
       unique no-free-coordinate class `U_C` (the `G_2` root subtorus `g2Subtorus`, `ML = 1/6`,
       `D = 1/3`), and
    2. the only proper `3`-dimensional subtori of `𝕋^7` with `ML < 2/11` are `U_A × 𝕋`, `U_B × 𝕋`,
       and `U_C × 𝕋`.
    Independently, V. Bonfioli (`doi:10.5281/zenodo.24357912`, Nov 2026, Theorem 1 & Section 8,
    Conjecture 19 / `conj:gap`) verified `ML = 1/6` on the `G_2` root subtorus of `𝕋^6` and
    conjectured for lists of `n` integer forms in `d ≥ 3` proportionality classes that
    `ML < 1/(n - 1)` occurs only for the exceptional `A_2`/`B_2`/`G_2` families. Read literally in
    terms of unsaturated `GL_2(ℤ)` list-equivalence without scaling, that list statement fails on
    non-primitive multiples such as `2 · F_{G_2}`; because `ML` depends only on the underlying
    connected subtorus `U ⊆ 𝕋^6` (invariant under `GL_2(ℚ)` reparametrization, or `GL_2(ℤ)` after
    saturation `u · R_u = I_2`), the corrected subtorus formulation at `n = 6` asserts that every
    proper no-free-coordinate `2`-subtorus `U ⊆ 𝕋^6` with `ML(U) < 1/5` is a signed coordinate
    permutation of `g2Subtorus`.
  Three open regimes remained for the **sharp `1/5` threshold** (`ML(U) ≥ 1/5`, `D(U) ≤ 3/10`) and
  full `n ≥ 5` top-band stabilization on `(3/10, 1/2]` at codimension `d = 4`:
  * **The sub-fifth band `2/11 ≤ ML(U) < 1/5` (`3/10 < D(U) ≤ 7/22`) at `n = 6`** (the corrected
    subtorus formulation of Bonfioli's Section 8 Conjecture 19 at `n = 6`, and the `[2/11, 1/5)` gap
    on `𝕋^6` above Theorem A4.1).
  * **The sub-fifth band `2/11 ≤ ML(U) < 1/5` (`3/10 < D(U) ≤ 7/22`) at `n = 7`**.
  * **All dimensions `n ≥ 8`**, where no `ML(U) ≥ 1/5` bound or free-coordinate splitting theorem
    was previously established.

Because every proper subtorus of codimension `≤ 3` satisfies `ML(U) ≥ 1/5` and `D(U) ≤ 3/10`
(`codim_le_three_loneliness_ge_fifth` in `FourRunners.lean`), combining this `3/10` ceiling with
Giri & Kravitz's general accumulation-point inclusion `acc(S_k(𝕋^n)) ⊆ S_{k + 1}(𝕋^n)` (2026,
Theorem 1.4, applied at `k = n - 4`) shows that `(3/10, 1/2]` is the discrete top band of
`S_{n - 4}(𝕋^n)` above its first accumulation ceiling. This package closes **all three** open
regimes unconditionally in Lean 4, establishing full codimension-`4` top-band stabilization across
**all `n ≥ 5`**.

## Main Verified Results

1. **Codimension `≤ 3` Ceiling `3/10` via Constructive Four-Runner Theorem (`FourRunners.lean`)**:
   * **`lonely_runner_four_nat` & `lonely_runner_le_four_distinct_abs`**: self-contained proof of
     the `4`-runner Lonely Runner Theorem (`LRC(4)`, Bienia–Goddyn–Gvozdjak–Sebő–Tarsi 1998).
   * **`codim_le_d_coalescing` & `codim_le_three_loneliness_ge_fifth`**: for every `0 < n ≤ k + 3`
     and every proper `k`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n`, `1/5 ≤ subtorusMaxLoneliness U` and
     `subtorusCenterDist U ≤ 3/10`.
2. **Sharp Codimension-Four No-Free-Coordinate Collapse for All `n ≥ 7`
   (`no_free_coord_codim_four_loneliness_ge_fifth` in `CodimensionFourCollapse.lean`;
   `CodimensionFourNoFreeCoordFifthThreshold` in `Questions.lean`)**:
   For every `n ≥ 7` and every proper `(n - 4)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n`
   without a free coordinate (`¬ HasFreeCoordinate U`),
   `1/5 ≤ subtorusMaxLoneliness U` and `subtorusCenterDist U ≤ 3/10`.
3. **Two-Sided Sharpness Certificates, Including the `G_2` Root Subtorus on `𝕋^6`
   (`exists_no_free_coord_codim_four_eq_fifth` in `CodimensionFourCollapse.lean`;
   `subtorusMaxLoneliness_g2Subtorus`, `no_free_coord_six_subtorus_eq_one_sixth` in
   `F5KernelAndG2.lean`; `CodimensionFourFifthThresholdTwoSidedSharpness` in `Questions.lean`)**:
   * **Threshold sharpness (`∀ n ≥ 7`)**: `U_n = T_{(1, 2, 3, 4)} × H_{(1, …, 1)} ⊆ (ℝ/ℤ)^n` is
     proper with no free coordinate and achieves `ML(U_n) = 1/5` and `D(U_n) = 3/10`.
   * **Dimension-cutoff sharpness (`n = 6`)**: `g2Subtorus = {(x, y, x + y, 2x + y, 3x + y, 3x + 2y)} + ℤ^6 ⊆ (ℝ/ℤ)^6`
     is proper with no free coordinate and achieves `ML(g2Subtorus) = 1/6` and
     `D(g2Subtorus) = 1/3`.
4. **Complete Classification of `2`-Dimensional Subtori of `𝕋^6` Below `1/5`
   (`six_torus_no_free_coord_below_fifth_eq_g2`, `six_torus_below_fifth_dichotomy` in
   `SixTorusClassification.lean`; `SixTorusNoFreeCoordBelowFifthClassification` in
   `Questions.lean`)**:
   Every proper `2`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^6` without a free coordinate
   satisfying `subtorusMaxLoneliness U < 1/5` is a signed coordinate permutation of `g2Subtorus`,
   and therefore satisfies `subtorusMaxLoneliness U = 1/6` and
   `subtorusCenterDist U = 1/3 ∈ S_1(𝕋^5)`. Consequently, every proper `2`-subtorus `U ⊆ (ℝ/ℤ)^6`
   with `ML(U) < 1/5` satisfies `HasFreeCoordinate U ∨ IsSignedCoordPerm U g2Subtorus`.
5. **Full Unconditional `n ≥ 5` Codimension-Four Top-Band Stabilization Above `3/10`
   (`six_torus_spectrum_stabilizes_above_three_tenths`,
   `codim_four_spectrum_stabilizes_above_three_tenths_from_five` in `SixTorusClassification.lean`;
   `SixTorusSpectrumStabilizationAboveThreeTenths`, `FullCodimensionFourTopBandStabilization` in
   `Questions.lean`)**:
   `S_2(𝕋^6) ∩ (3/10, 1/2] = S_1(𝕋^5) ∩ (3/10, 1/2]`, and combining this `n = 6` equality with the
   `n ≥ 6` reduction (`codim_four_spectrum_stabilizes_above_three_tenths`, together with the
   tautological `n = 5` base identity) yields `n ≥ 5` stabilization across `(3/10, 1/2]`:
   `∀ n ≥ 5, S_{n - 4}(𝕋^n) ∩ (3/10, 1/2] = S_1(𝕋^5) ∩ (3/10, 1/2]`.

## Proof Architecture

### Part I: `𝔽_5` Saturated-Kernel & Shift-Scale Collapse for All `n ≥ 7`

Representing a proper no-free-coordinate `(n - 4)`-subtorus `U ⊆ (ℝ/ℤ)^n` (`n ≥ 7`, `k = n - 4 ≥ 3`)
as `charSubtorus C = {x ∈ ℝ^n : C x ∈ ℤ^4}` for a surjective `C : Fin 4 → Fin n → ℤ` with no zero
column and no `ℚ`-coloop:

1. **Mod-`5` Zero-Column Elimination (`exists_fifth_point_of_mod5_zero_col`)**:
   Any mod-`5` zero column of `C` lifts from codimension `3` via `[1/4, 3/4]` width `1/2 ≥ 1/5`.
2. **Saturated Integer Kernel Basis and `𝔽_5`-Coloop Count `s ∈ {0, 1, 2, 3}`
   (`saturated_kernel_basis_four`, `loneliness_ge_fifth_of_no_f5_coloop`)**:
   * **`s = 0`**: `exists_f5_nowhere_zero_kernel_of_no_coloop` constructs a nowhere-zero `𝔽_5`
     kernel vector `y ∈ (𝔽_5^×)^n`, lifting directly to `x = y / 5 ∈ charSubtorus C`.
   * **`1 ≤ s ≤ 3`**: coupled continuous + `5`-torsion perturbation `θ = m θ₀ + w / 5` closes
     `s = 3` (`exists_f5_shift_s3`), `s = 2` (`exists_f5_shift_s2`), and `s = 1`
     (`exists_f5_shift_scale_s1`).

### Part II: `ℙ^1(𝔽_5)` Bijection & `6 → 5 → 4 → 3 → 2` Korkine–Zolotarev Ellipsoid DAG on `𝕋^6`

At `n = 6` (`k = 2`), `5`-torsion alone cannot witness `ML ≥ 1/5` on `g2Subtorus` because the `6`
columns of `g2Generators mod 5` biject onto all `6` projective lines of `ℙ^1(𝔽_5)` (`5 + 1 = 6`).
Our proof turns this obstruction into a rigid two-stage classification:

1. **Projective `ℙ^1(𝔽_5)` Generator Structure Theorem (`SixTorusF5Certs.lean`,
   `SixTorusF5Structure.lean`)**:
   For every proper no-free-coordinate `2`-subtorus `U ⊆ (ℝ/ℤ)^6` with `ML(U) < 1/5`, extracting a
   saturated `2 × 6` integer generator matrix `u` with integer right inverse `R_u` (`u · R_u = I_2`)
   and ruling out `s_cnt ∈ {1, 2, 3, 4}` `5`-divisible columns via coupled continuous + `5`-torsion
   shifts (`exists_f5_shift_s3_2d`, `exists_f5_shift_s2_2d`, `s1Cert0_ok`–`s1Cert3_ok`) proves
   `s_cnt = 0` and pairwise non-vanishing of all `\binom{6}{2} = 15` `2 × 2` column determinants
   modulo `5` (`six_torus_below_fifth_generator_structure`), forcing the `6` columns of `u mod 5` to
   biject onto `ℙ^1(𝔽_5)`.
2. **Successive Korkine–Zolotarev `3/4` Ellipsoid Reduction DAG `d = 6 → 5 → 4 → 3 → 2`
   (`SixTorusKZLinearAlgebra.lean`, `SixTorusKZVerifier.lean`, `SixTorusKZSoundness.lean`,
   `SixTorusKZMod5.lean`, `SixTorusDAGNodes.lean`, `SixTorusCertD*.lean`, `SixTorusCertAll.lean`,
   `SixTorusKZEngine.lean`, `SixTorusClassification.lean`)**:
   * At each dimension `d ∈ {6, 5, 4, 3}`, `u = A · B` where `A : 2 × d` is right-invertible over
     `ℤ` (`A · R = I_2`) and `B : d × 6` has positive-definite Gram matrix `G = B Bᵀ` with exact
     integer adjugate `adj = (det G) G⁻¹`. Since `\operatorname{rank}(\ker_ℤ(A)) = d - 2 ≥ 1`,
     `\ker_ℤ(A)` contains a `G⁻¹`-shortest primitive vector `c ∈ ℤ^d` (`A c = 0`, `q = cᵀ adj c`).
   * **KZ `3/4` Lower Bound (`ValidGram.kz_three_quarters_bound`)**: projecting orthogonal to `c`
     by a unimodular split `(B', W')` (`B' c = 0`, `B' W' = I_{d-1}`) produces a `(d - 1)`-dimensional
     child lattice whose shortest kernel vector satisfies `4 (det G) q_{child} ≥ 3 q²`.
   * **Dual Nearest-Plane Residual Bound (`ValidGram.exists_approx_d{3,4,5}`)**: by inductive Babai
     nearest-plane rounding across the remaining `d - 2` kernel directions, for every dual rational
     probe `θ ∈ (ℤ/1024)^d` there exist `φ ∈ ℝ^2` and an integer shift `z ∈ ℤ^d` such that the
     residual `η = θ - Aᵀ φ - z` satisfies `|c · η| = distInt(c · θ)` and
     `ηᵀ G η ≤ (distInt(c · θ)² + κ_d) · ((det G) / q)` with `κ_3 = 0`, `κ_4 = 1/3`, and
     `κ_5 = 7/9` (and `exists_approx_d6_id` with `κ_6 = 37/27` at `d = 6`). Combining Cauchy–Schwarz
     on the columns of `B` with this residual bound caps `q ≤ maxQ` whenever `ML(U) < 1/5` and
     prunes candidates via lifted `1/1024`-grid witnesses (`checkLiftedBall5`, `checkLiftedBall4`,
     `checkLiftedRat3`), exact rational SOS upper-triangular Cholesky decompositions (`checkSOS5`,
     `checkSOS4`, `checkSOS3`), and `𝔽_5` quotient admissibility (`isAdmMod5_4x6`, `isAdmMod5_3x6`,
     `isAdmMod5_2x6`).
   * **Signed Hyperoctahedral (`B_6`) Canonicalization onto `g2Subtorus`**: every surviving active
     transition across the `24` depth-`1` (`d = 5`), `634` depth-`2` (`d = 4`), and `2,046`
     depth-`3` (`d = 3`) canonical Gram nodes merges onto the unique surviving depth-`4` (`d = 2`)
     terminal node (`det G = 48`), which is verified by exact unimodular `GL_2(ℤ)` equivalence to
     be a signed coordinate permutation of `g2Subtorus`.

## Module Layout

| File | Contents |
| --- | --- |
| `F5KernelAndG2.lean` | `2`D `G_2` root subtorus `g2Subtorus ⊆ 𝕋^6` (`ML = 1/6`, `D = 1/3`) and `s = 0` nowhere-zero `𝔽_5`-kernel theorem (`loneliness_ge_fifth_of_no_f5_coloop` for all `n ≥ 7`) |
| `FourRunners.lean` | Multiplicative mod-`5` shift-scale engine, self-contained `4`-runner Lonely Runner Theorem (`lonely_runner_four_nat`), rational maximum-slope coalescing, and `codim_le_three_loneliness_ge_fifth` |
| `F5Masks.lean` | Precompiled pure-`Nat`/`Bool` `25`-bit and `125`-bit `𝔽_5` covering certificates for `n ≥ 7` verified by kernel `decide` |
| `F5ShiftScale.lean` | Finite-field `𝔽_5` shift and shift-scale covering theorems for `s ∈ {1, 2, 3}` (`n ≥ 7`) |
| `CodimensionFourCollapse.lean` | `Fin 4` lattice-basis alignment, mod-`5` zero-column reduction, saturated `ker_ℤ(C)` decomposition, `no_free_coord_codim_four_loneliness_ge_fifth` (`∀ n ≥ 7`), sharpness (`exists_no_free_coord_codim_four_eq_fifth`), and `n ≥ 6` top-band stabilization |
| `SixTorusF5Certs.lean` | Precompiled `𝔽_5` pair/triple shift-scale covering certificates (`exists_f5_shift_s3_2d`, `exists_f5_shift_s2_2d`, `s1Cert0_ok`–`s1Cert3_ok`) on `𝕋^6` |
| `SixTorusF5Structure.lean` | Projective `ℙ^1(𝔽_5)` generator structure theorem (`six_torus_below_fifth_generator_structure`) for proper no-free-coordinate `2`-subtori of `𝕋^6` with `ML(U) < 1/5` |
| `SixTorusKZLinearAlgebra.lean` | Pure-`Nat`/`Int` arithmetic bridge specs (`intEq_eq_true`, `isqrtChecked_eq_some`, `gcd5Opt_eq_some`, `gcd6Opt_le4`), matrix/Gram conversions, determinants (`det3_eq`–`det5_eq`), and exact SOS Cholesky specs (`checkSOS3_spec`–`checkSOS5_spec`) |
| `SixTorusKZVerifier.lean` | Pure-`Nat`/`Int`/`Bool` bias-encoded verifier for the `6 → 5 → 4 → 3 → 2` KZ ellipsoid DAG (SOS Cholesky bounds, dual ball filters, `𝔽_5` admissibility, RREF sublattice enumeration, and `B_6` edge certificates) |
| `SixTorusKZSoundness.lean` | Korkine–Zolotarev `3/4` lower bound (`ValidGram.kz_three_quarters_bound`), dual nearest-plane residual bounds (`ValidGram.exists_approx_d{3,4,5}`, `exists_approx_d6_id`), and soundness theorems for bias-encoded verifier predicates (`checkLiftedBall5_sound`, `checkLiftedBall4_sound`, `checkLiftedRat3_sound`) |
| `SixTorusKZMod5.lean` | `𝔽_5` quotient projection soundness (`piC{5,4,3}Mat_eq_some_spec`), base-`7` `ℙ^1(𝔽_5)` bijection tables, RREF sublattice completeness (`validD2Lines_complete`, `validD3Lines_complete`), and depth-`0` root exhaustion (`allDepth0Roots_complete`) |
| `SixTorusDAGNodes.lean` & `SixTorusCert*.lean` | Canonical depth-`1`/`2`/`3` lattice node trees (`24` + `634` + `2,046` nodes) and sharded kernel-checked `decide +kernel` verification certificates (`SixTorusCertD1_0..7`, `SixTorusCertD2_0..22`, `SixTorusCertD3_0..8`, aggregated in `SixTorusCertAll.lean`) |
| `SixTorusKZEngine.lean` | End-to-end inductive soundness of depth-`3`, depth-`2`, and depth-`1` KZ DAG verification (`sixTorus_kz_dag_main_of_certs`) |
| `SixTorusClassification.lean` | Five-runner Dirichlet witness `T_{(1,2,3,4,5)}` (`D = 1/3 ∈ S_1(𝕋^5)`), `six_torus_no_free_coord_below_fifth_eq_g2`, `six_torus_below_fifth_dichotomy`, `six_torus_spectrum_stabilizes_above_three_tenths`, and `codim_four_spectrum_stabilizes_above_three_tenths_from_five` (`∀ n ≥ 5`) |
| `Questions.lean` | Top-level settled summary propositions (`Theorems 1–6`) and open frontier conjecture (`CodimensionFourSubtorusSpectrumConjecture`) |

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
  and torsion points*, Zenodo v1.0.0 (https://doi.org/10.5281/zenodo.24357912;
  https://github.com/ElVec1o/lonely-runner-root-torus), Theorem 1 and Section 8, Conjecture 19.
* F. Cordella (2026), *Odd denominators in the Lonely Runner spectrum for six speeds*,
  `arXiv:2609.03444v2` (https://arxiv.org/abs/2609.03444;
  https://doi.org/10.48550/arxiv.2609.03444), Theorems 3.7–3.8.
* V. Jain and N. Kravitz (2026), *Relative Lonely Runner spectra*, Combinatorial Theory 6(1)
  (https://doi.org/10.5070/c66165688; preprint `arXiv:2411.12684`).
* W. Bienia, L. Goddyn, P. Gvozdjak, A. Sebő, and M. Tarsi (1998), *Flows, view obstructions, and
  the lonely runner*, J. Combin. Theory Ser. B 72(1), 1–9
  (https://doi.org/10.1006/jctb.1997.1770).

## Result Package Layout

This package follows the `TruthMines/Results/LonelyRunnerCodimensionFour/` specification/proof split:
[`Statement.lean`](Statement.lean) declares the public `Claim.*` propositions and supporting definitions, and [`Solution.lean`](Solution.lean) proves them with standard Lean kernel axioms only.

- `TruthMines.Results.LonelyRunnerCodimensionFour.Claim.codimensionFourNoFreeCoordFifthThreshold` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerCodimensionFour.codimensionFourNoFreeCoordFifthThreshold`)
- `TruthMines.Results.LonelyRunnerCodimensionFour.Claim.codimensionFourFifthThresholdTwoSidedSharpness` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerCodimensionFour.codimensionFourFifthThresholdTwoSidedSharpness`)
- `TruthMines.Results.LonelyRunnerCodimensionFour.Claim.codimensionFourSpectrumStabilizationAboveThreeTenths` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerCodimensionFour.codimensionFourSpectrumStabilizationAboveThreeTenths`)
- `TruthMines.Results.LonelyRunnerCodimensionFour.Claim.sixTorusNoFreeCoordBelowFifthClassification` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerCodimensionFour.sixTorusNoFreeCoordBelowFifthClassification`)
- `TruthMines.Results.LonelyRunnerCodimensionFour.Claim.sixTorusSpectrumStabilizationAboveThreeTenths` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerCodimensionFour.sixTorusSpectrumStabilizationAboveThreeTenths`)
- `TruthMines.Results.LonelyRunnerCodimensionFour.Claim.fullCodimensionFourTopBandStabilization` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerCodimensionFour.fullCodimensionFourTopBandStabilization`)

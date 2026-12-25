# Binary code rate bounds and the complex Horn–channel hierarchy

For every relative distance `0 < δ < 1/2`, Lean proves that the **full complex**
Horn–channel exponent strictly decreases from one to two, two to three, and
three to four rows. In every dimension, size `m` is strictly beaten by **every
size greater than `2m`**. Thus there are infinitely many strict adjacent steps.
The first unresolved step is four to five rows.

## What the proof preserves

Write `Cₘ` and `Rₘ` for the complex and real exponents at matrix size `m`.
In the code, their level is `r = m - 1`. Following
[Gay, Jeronimo, and Liu, Definition 8.2](https://arxiv.org/pdf/2608.20287#page=38),
take PSD square roots `A, B` with `tr(A² + B²) = 1`. The objective is
`Φ = S(A²) + S(B²) − S(A² + B²)`, where `S` is unnormalized base-two
von Neumann entropy. The infimum uses the strict constraint
`Γ = 2 Re tr(AB) > 1 − 2δ`. Statements about minimizers use `Γ ≥ 1 − 2δ`.

**Through size three**, every complex pair has a real pair of the same size
with the same three spectra and the same overlap. Preserving the overlap is
essential because it can vary even when the three spectra are fixed
([discussion after Corollary 8.5](https://arxiv.org/pdf/2608.20287#page=40)).
The transfer includes singular matrices and repeated eigenvalues.

1. In the relative eigenbasis, let `Pᵢⱼ = |Uᵢⱼ|²`. For size three, any three
   real linear tests of `P` can be matched simultaneously by the entrywise
   squares of one orthogonal matrix. The row and column sums leave four
   degrees of freedom. Move in a direction preserving all three tests until
   the triangle for the first two rows degenerates. Real signs then make the
   rows orthogonal, and their cross product supplies the third. The triangle
   criterion is classical ([Bengtsson et al., Eqs. (21)–(23)](https://arxiv.org/pdf/math/0402325#page=13)).
2. Choose the three tests to give `tr(AB)`, `tr(A²B²)`, and
   `tr(A⁴B²) + tr(A²B⁴)`. With the individual spectra fixed, the last two
   determine the second and third moments of `A² + B²`. Its trace is fixed,
   so these moments determine its characteristic polynomial through size three.
3. Hence `Cₘ = Rₘ` for `m ≤ 3`. The closed minimum exists and equals the
   strict infimum at these sizes. Both square roots of **every** complex
   minimizer are positive definite, by spectrum preservation and the real
   minimizer theorem. The strict step follows from `Cₘ₊₁ ≤ Rₘ₊₁ < Rₘ = Cₘ`.
   Equality of the two exponents at size four is unnecessary.

**In all sizes**, writing each complex matrix as a real block matrix on real
and imaginary parts duplicates each eigenvalue of a Hermitian matrix.
Scaling both square roots by `1/√2` restores the trace and overlap. The
entropy corrections cancel in `Φ` by trace additivity. Consequently the two
families attain exactly the same set of pairs `(Γ, Φ)` over all finite sizes,
and `R₂ₘ ≤ Cₘ ≤ Rₘ`. The strict real hierarchy gives `Cₙ ≤ Rₙ < R₂ₘ ≤ Cₘ`
whenever `n > 2m`. In particular, some adjacent step with source size in
`[m, 2m]` is strict.

**Remaining problem.** The original `ComplexHornChannelStrictHierarchyConjecture`
is equivalent to proving `Cₘ₊₁ < Cₘ` only for `m ≥ 4` with `Cₘ ≤ Rₘ₊₁`.
These results concern the optimization in the Horn–channel bound. The general
coding theorem relating it to asymptotic binary code rates is external
([Theorem 8.3](https://arxiv.org/pdf/2608.20287#page=38)).

## Literature Context

1. **Omar Alrabiah & Venkatesan Guruswami**, *Binary code rate bounds via classical–quantum channels*,
   `arXiv:2608.09347` (August 10, 2026), <https://arxiv.org/abs/2608.09347>: established the
   *pretty good criterion* (`R₂(δ) ≤ χ(σ₀, σ₁)` whenever `p_e(σ₀, σ₁) < δ`), posed **Open Problem 1**
   on optimizing `(σ₀, σ₁)` across arbitrary finite dimensions `d ≥ 2`, and noted in Section 1.2
   the structural correspondence between four-dimensional output-symmetric cq channels and the
   concurrent honeycomb `MRRW₂` improvement.
2. **William Gay, Fernando Granha Jeronimo, & Lenny Liu**, *The Honeycomb Framework for Code Bounds*,
   `arXiv:2608.20287` (August 20, 2026), <https://arxiv.org/abs/2608.20287>: introduced two-row
   hyperoctahedral moving-projection bounds (`κ_HC(δ)`) and the infinite Horn–channel hierarchy
   `κ_{ch, ℂ}^{[r]}(δ)` on `(r + 1) × (r + 1)` complex Hermitian PSD pairs `(K, L) ∈ 𝓚_{r+1}` (with
   the real orthogonal `O(r + 1)` subfamily noted after Eq. (103)), proving strict step decrease in
   [Proposition 8.6](https://arxiv.org/pdf/2608.20287#page=40) conditionally under positive-definiteness of a minimizer and reporting numerical
   evaluations for `κ_ch^{[2]}` in [Table 3](https://arxiv.org/pdf/2608.20287#page=51).
3. **Alexander Barg**, *Comments on the recent improvements of the MRRW bounds*, `arXiv:2609.01860`
   (September 1, 2026), <https://arxiv.org/abs/2609.01860>: formulated an LP-free finite-length
   moving-subspace projection theorem (Theorem 5.1) via harmonic subspaces `ℋ_k` and sub-stochastic
   tridiagonal operators `J^{(k)}`.
4. **Zicheng Ye**, *Graph-Theoretic Approaches to Coding Bounds via Coset Graphs*, `arXiv:2611.41378`
   (November 30, 2026), <https://arxiv.org/abs/2611.41378>: streamlined the Alon–Boppana /
   Friedman coset-graph spectral proof of the first MRRW bound.
5. **Akhiiarov et al.**, [*Quantum channel bounds for constant-composition codes*, Theorem 5.1](https://arxiv.org/pdf/2611.10827#page=13),
   prove unconditional strict steps for a flagged optimization. The rank cap there
   applies separately within each flag. Here one pair must realize both the
   overlap and entropy cost at the prescribed size.

## Benchmark Comparison at `δ = 1 / 5 = 0.200`

| Bound / Method | Value at `δ = 0.200` | Rigorous Status |
| :--- | :---: | :--- |
| First MRRW bound `M₁(1/5) = H₂(1/10)` (1977) | `0.468995594` (`> 0.468992` certified here) | Classical |
| Second MRRW bound `M₂(1/5)` (1977) | `0.461359604` | Classical |
| Alrabiah–Guruswami 2MQC / `κ_bin(1/5)` (`arXiv:2608.09347`) | `0.459676098` | Analytical 2D cq |
| Balanced honeycomb `κ_bal(1/5)` (`arXiv:2608.20287`) | `0.458906663` | 2-row honeycomb |
| First honeycomb `κ_HC(1/5) = κ_ch^{[1]}(1/5)` (`arXiv:2608.20287`) | `0.458906624` | 2-row honeycomb |
| **Certified rational rank-three `SO(3, ℚ)` witness (`Statement.lean`, `Solution.lean`, `CertifiedRankThreeRateRecord.lean`)** | **`κ_{ch, ℂ}^{[2]}(1/5) = κ_{ch, ℝ}^{[2]}(1/5) < 11469 / 25000 = 0.45876`** | **Pure-kernel Lean 4 certificate** |

## Machine-Checked Modules

| Module | Main Theorems | Mathematical Content |
| :--- | :--- | :--- |
| `MovingSubspaceFiniteBounds.lean` | `moving_subspace_perron_code_card_bound`, `moving_subspace_code_card_bound`, `movingTransition_sum_eq_one_sub_defect`, `movingTransition_conservative_iff_ground_harmonic`, `movingTransition_strictly_substochastic_of_pos_harmonic` | Barg Theorem 5.1 in sharpened shell-weighted Perron form and ambient fusion-frame form, plus exact harmonic leakage dichotomy (`p_{i,i+1} + p_{i,i-1} = 1 ↔ k = 0`, `< 1` for `1 ≤ k ≤ n`). |
| `ClassicalQuantumPrettyGoodBarriers.lean` | `blockChannel_output_symmetric`, `blockChannel_pgm_error_eq_half_sub_overlap`, `pureState_cq_holevo_ge_firstMrrwRate`, `commuting_hornChannel_ge_firstMrrwRate`, `commuting_cq_holevo_ge_eliasBassalygoRate` | Regularization-free Moore–Penrose `2m × 2m` block-isometric output-symmetric cq-channel embedding of real `(K, L)` pairs and sharp infinite-dimensional barriers for pure-state cq channels, commuting cq channels, and commuting Horn–channel pairs. |
| `HornChannelSpectralCore.lean` | `continuousOn_vonNeumannEntropy_posSemidef_bounded`, `klein_bogoliubov_equal_trace_sandwich`, `exists_hornChannel_global_minimizer`, `hornChannelExponent_le_of_open_feasible`, `hornChannelExponent_zero_eq_firstMrrwRate` | Real symmetric spectral von Neumann entropy functional calculus, Weierstrass polynomial continuity on bounded PSD cones, quadratic Klein–Bogoliubov relative-entropy sandwich, compactness/attainment of `κ_{ch, ℝ}^{[r]}(δ)`, and coherence-boost open/closed equivalence. |
| `CertifiedRankThreeRateRecord.lean` | `hornChannel_rank_three_one_fifth_lt_record`, `firstMrrwRate_one_fifth_gt_benchmark`, `hornChannel_rank_three_one_fifth_strictly_beats_firstMrrw` | Five-term `artanh` logarithm bounds, rational `SO(3, ℚ)` Cayley witness at `δ = 1/5`, Sarrus cubic eigenvalue bracketing, and pure-kernel proof of `κ_{ch, ℝ}^{[2]}(1/5) < 11469 / 25000 = 0.45876`. |
| `HornChannelInfiniteStrictHierarchy.lean` | `hornChannel_global_minimizer_posDef`, `hornChannelExponent_succ_lt`, `hornChannelExponent_strictAnti`, `hornChannel_rank_three_lt_honeycomb` | Unconditional strict hierarchy for the real orthogonal `O(r + 1)` subfamily: simultaneous-diagonalization dichotomy, Givens–Cayley zero-mode elimination (`A*.PosDef ∧ B*.PosDef`), Cayley–Schur rank-opening perturbation, and strong-induction proof of `κ_{ch, ℝ}^{[r+1]}(δ) < κ_{ch, ℝ}^{[r]}(δ)` for all `r ≥ 0` and `δ ∈ (0, 1/2)`. |
| `OrthostochasticProjection.lean` | `Orthostochastic.three_tests`, `Orthostochastic.tests_of_level_le_two` | Simultaneous orthogonal realization of three linear tests on squared unitary entries through size three. |
| `HermitianPairTransfer.lean` | `HermitianPair.real_realization` | Preservation of the three characteristic polynomials and the mixed trace at fixed size through three rows. |
| `HornChannelRealification.lean` | `Realification.realize` | Complex definitions and exact transfer of normalized pairs to twice the real dimension. |
| `Statement.lean`, `Solution.lean`, `ComplexHornChannel.lean` | `finiteHornChannel_attainable_iff`, `complexHornChannelExponent_lt_of_double_lt`, `exists_complexHornChannel_strict_step`, `complexHornChannelExponent_eq_real`, `exists_complexHornChannel_minimizer`, `complexHornChannel_minimizer_posDef`, `complexHornChannelExponent_succ_lt`, `complexHornChannelStrictHierarchyConjecture_iff` | Unrestricted attainable region, strict improvements, low-dimensional minimizers, and the remaining adjacent-step question. Public specifications (`Claim.*`) live in `Statement.lean`, public theorems in `Solution.lean`, and complex-hierarchy proofs in `ComplexHornChannel.lean`. |

# Binary Code Asymptotic Rate–Distance Bounds: Unconditional Infinite Strict Horn–Channel Hierarchy, Certified Rational Rank-Three Record, Moving-Subspace Projections, and CQ-Channel Barriers

Pure-kernel Lean 4 formalization resolving Gay, Jeronimo, and Liu's rank-opening problem
(`arXiv:2608.20287`, Proposition 9.5 & Section 9) unconditionally across all hierarchy levels
`r ≥ 0` and all relative distances `δ ∈ (0, 1/2)`, certifying a machine-checked rational rank-three
rate bound `κ_ch^{[2]}(1/5) < 11469 / 25000 = 0.45876` strictly beating MRRW-1, MRRW-2, 2MQC, and
the honeycomb bound `κ_HC(1/5)`, and formalizing Barg's finite-length moving-subspace projection
bounds (`arXiv:2609.01860`) and exact Moore–Penrose block-isometric classical–quantum channel
embeddings and infinite-dimensional commuting barriers (`arXiv:2608.09347`).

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
   `κ_ch^{[r]}(δ)` on `(r + 1) × (r + 1)` positive-semidefinite pairs `(K, L) ∈ 𝓚_{r+1}`, proving
   strict step decrease `κ_ch^{[r+1]}(δ) < κ_ch^{[r]}(δ)` in Proposition 9.5 **only conditionally**
   under positive-definiteness of a minimizer `(K, L)` and reporting uncertified numerical
   evaluations for `κ_ch^{[2]}` in Table 5.
3. **Alexander Barg**, *Comments on the recent improvements of the MRRW bounds*, `arXiv:2609.01860`
   (September 1, 2026), <https://arxiv.org/abs/2609.01860>: formulated an LP-free finite-length
   moving-subspace projection theorem (Theorem 5.1) via harmonic subspaces `ℋ_k` and sub-stochastic
   tridiagonal operators `J^{(k)}`.
4. **Zicheng Ye**, *Graph-Theoretic Approaches to Coding Bounds via Coset Graphs*, `arXiv:2611.41378`
   (November 30, 2026), <https://arxiv.org/abs/2611.41378>: streamlined the Alon–Boppana /
   Friedman coset-graph spectral proof of the first MRRW bound.

## Benchmark Comparison at `δ = 1 / 5 = 0.200`

| Bound / Method | Value at `δ = 0.200` | Rigorous Status |
| :--- | :---: | :--- |
| First MRRW bound `M₁(1/5) = H₂(1/10)` (1977) | `0.468995594` (`> 0.468992` certified here) | Classical |
| Second MRRW bound `M₂(1/5)` (1977) | `0.461359604` | Classical |
| Alrabiah–Guruswami 2MQC / `κ_bin(1/5)` (`arXiv:2608.09347`) | `0.459676098` | Analytical 2D cq |
| Balanced honeycomb `κ_bal(1/5)` (`arXiv:2608.20287`) | `0.458906663` | 2-row honeycomb |
| First honeycomb `κ_HC(1/5) = κ_ch^{[1]}(1/5)` (`arXiv:2608.20287`) | `0.458906624` | 2-row honeycomb |
| **Certified rational rank-three witness (`CertifiedRankThreeRateRecord.lean`)** | **`< 11469 / 25000 = 0.45876`** | **Pure-kernel Lean 4 certificate** |

## Machine-Checked Modules

| Module | Main Theorems | Mathematical Content |
| :--- | :--- | :--- |
| `MovingSubspaceFiniteBounds.lean` | `moving_subspace_perron_code_card_bound`, `moving_subspace_code_card_bound`, `movingTransition_sum_eq_one_sub_defect`, `movingTransition_conservative_iff_ground_harmonic`, `movingTransition_strictly_substochastic_of_pos_harmonic` | Barg Theorem 5.1 in sharpened shell-weighted Perron form and ambient fusion-frame form, plus exact harmonic leakage dichotomy (`p_{i,i+1} + p_{i,i-1} = 1 ↔ k = 0`, `< 1` for `1 ≤ k ≤ n`). |
| `ClassicalQuantumPrettyGoodBarriers.lean` | `blockChannel_output_symmetric`, `blockChannel_pgm_error_eq_half_sub_overlap`, `pureState_cq_holevo_ge_firstMrrwRate`, `commuting_hornChannel_ge_firstMrrwRate`, `commuting_cq_holevo_ge_eliasBassalygoRate` | Regularization-free Moore–Penrose `2m × 2m` block-isometric output-symmetric cq-channel embedding of `(K, L) ∈ 𝓚_m` and sharp infinite-dimensional barriers for pure-state cq channels, commuting cq channels, and commuting Horn–channel pairs. |
| `HornChannelSpectralCore.lean` | `continuousOn_vonNeumannEntropy_posSemidef_bounded`, `klein_bogoliubov_equal_trace_sandwich`, `exists_hornChannel_global_minimizer`, `hornChannelExponent_le_of_open_feasible`, `hornChannelExponent_zero_eq_firstMrrwRate` | Spectral von Neumann entropy functional calculus, Weierstrass polynomial continuity on bounded PSD cones, quadratic Klein–Bogoliubov relative-entropy sandwich, compactness/attainment of `κ_ch^{[r]}(δ)`, and coherence-boost open/closed equivalence. |
| `CertifiedRankThreeRateRecord.lean` | `hornChannel_rank_three_one_fifth_lt_record`, `firstMrrwRate_one_fifth_gt_benchmark`, `hornChannel_rank_three_one_fifth_strictly_beats_firstMrrw` | Five-term `artanh` logarithm bounds, rational `SO(3, ℚ)` Cayley witness in `𝓚_3` at `δ = 1/5`, Sarrus cubic eigenvalue bracketing, and pure-kernel proof of `κ_ch^{[2]}(1/5) < 11469 / 25000 = 0.45876`. |
| `HornChannelInfiniteStrictHierarchy.lean` | `hornChannel_global_minimizer_posDef`, `hornChannelExponent_succ_lt`, `hornChannelExponent_strictAnti`, `hornChannel_rank_three_lt_honeycomb` | Unconditional resolution of Gay–Jeronimo–Liu's rank-opening problem: simultaneous-diagonalization dichotomy, Givens-Cayley zero-mode elimination (`A*.PosDef ∧ B*.PosDef`), Cayley–Schur rank-opening perturbation, and strong-induction proof of `κ_ch^{[r+1]}(δ) < κ_ch^{[r]}(δ)` for all `r ≥ 0` and `δ ∈ (0, 1/2)`. |
| `Questions.lean` | `#frontier` propositions & proofs | Registers all six settled theorems alongside the open asymptotic binary Gilbert–Varshamov rate conjecture. |

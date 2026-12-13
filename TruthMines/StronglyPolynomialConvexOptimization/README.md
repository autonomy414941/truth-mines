# Strongly Polynomial Convex Optimization and Ordered-Field Linear Programming (`TruthMines.StronglyPolynomialConvexOptimization`)

Multi-stage pure-kernel Lean 4 campaign targeting the unformalized flagship theorems of
[*Strongly polynomial linear programming*](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Strongly-polynomial-linear-programming-November-24-2026)
(November 24, 2026; `openai/math` commit `0a7d702b`, Apache-2.0):

1. **Strongly Polynomial Monotone Linear Complementarity (`Theorem 6.1` / `\ref{thm:lcp}`)** over
   `ℚ` (with polynomial bit bounds), `ℝ`, and arbitrary ordered fields `K` — completely unformalized
   (`0` modules) in `openai/math`.
2. **Strongly Polynomial Monotone Affine Variational Inequalities and General Convex Quadratic
   Programming (`Corollary 6.2` / `\ref{cor:qp}`)** over `ℚ`, `ℝ`, and arbitrary ordered fields `K`
   — completely unformalized in `openai/math`, resolving the 1979 Kozlov–Tarasov–Khachiyan /
   Vavasis strong-polynomiality problem for general convex quadratic programming
   `min {(1/2) xᵀ G x + cᵀ x : A x ≤ b}` (`G` symmetric positive semidefinite).
3. **Strongly Polynomial Single and Proportional-Hessian Lorentz / Second-Order Cone Feasibility
   (`Corollary 6.3` / `\ref{cor:lor}`)** over `ℝ` — completely unformalized in `openai/math`.
4. **Smale's 9th Problem over `ℝ` and Arbitrary Ordered Fields (`Theorem 1.1` /
   `StronglyPolynomialOrderedFieldFeasibility`)** — `openai/math` formalized only rational (`ℚ`)
   linear feasibility and optimization (`strongly_polynomial_feasibility` /
   `strongly_polynomial_optimization`) and left `StronglyPolynomialOrderedFieldFeasibility` at the
   end of `Specification.lean` without a proof.

## Shared `TruthMines/Core/Optimization/` Foundations (Apache-2.0)

* `TruthMines/Core/Optimization/OrderedFieldRAM.lean`: Uniform ordered-field scalar/address RAM
  (`Instr`, `Program`, `State K`, `step`, `Trace`, `runExactly`), dimension-polynomial step and
  rational bit-size envelopes (`polyBound`, `ratBits`, `totalBits`, `scalarBound`), and
  strictly monotone field-homomorphism trace transfer and descent (`execInstr_map`, `step_map`,
  `runExactly_map`, `map_trace`, `descends_trace`).
* `TruthMines/Core/Optimization/FarkasAndSlackDuality.lean`: Conic Carathéodory support
  sparsification (`independent_nonneg_sum_supported`, `sparse_nonneg_sum_supported`,
  `sparse_certificate_supported`, `sparse_certificate`), Fourier–Motzkin ordered-field Farkas
  alternatives (`alternative`, `sparse_alternative`, `certificate_excludes_feasible`,
  `conic_farkas_alternative`), and homogeneous marked-coordinate slack subspace duality
  (`subspace_coordinate_alternative`, `slackMap`, `slack_primal_iff`, `slack_orthogonal_iff`,
  `slack_dual_iff`).

## Stage 1 — Settled Structural, Convex-Analytic, Reduction, and Descent Backbone (`0 sorry`)

1. **Monotone Matrix Calculus, Congruence Weighted-SOS Factorization, and Extension Persistence
   (`MonotoneMatricesAndCongruence.lean`)**:
   - Equivalence of `IsMonotoneMatrix M` (`∀ v, 0 ≤ vᵀ M v`) with positive semidefiniteness of
     `M + Mᵀ` (`isMonotoneMatrix_iff_symmPart`), isotropic kernel characterization
     `vᵀ M v = 0 ↔ (M + Mᵀ) v = 0` (`monotone_quadForm_eq_zero_iff`), convexity of `v ↦ vᵀ M v`
     (`monotone_quadForm_convex`), and square-root-free symmetric-PSD cross bound
     (`symm_psd_cross_le`).
   - **Lagrange–Sylvester Congruence Weighted-SOS Factorization (`isSymm_weighted_sos_of_psd`)**:
     every symmetric positive semidefinite matrix `S ∈ K^{N × N}` over an arbitrary ordered field `K`
     factors over `K` as `S = Cᵀ * Matrix.diagonal d * C` with `0 ≤ d`.
   - **Universal Ordered-Field Persistence of Matrix Monotonicity (`isMonotoneMatrix_map_iff`)**:
     for every strictly monotone field embedding `f : K →+* L` (including embedding a non-Archimedean
     ordered field into its real closure), `IsMonotoneMatrix (M.map f) ↔ IsMonotoneMatrix M`,
     formalizing the congruence-persistence step in `quadratic.tex` §6.3.

2. **Monotone Linear Complementarity Theory (`MonotoneComplementarity.lean`)**:
   - Coordinatewise complementarity (`monotoneLCPSolution_iff_coordwise`), dual certificate mutual
     exclusion (`monotoneLCP_certificate_excludes_linearFeasible`,
     `monotoneLCP_certificate_excludes_solution`), and ordered-field linear-feasibility dichotomy
     (`monotoneLCP_linearFeasible_or_certificate`).
   - **Cottle's Quadratic-Stationarity Theorem (`cottle_stationarity_identity`,
     `cottle_lcp_of_stationarity`)**: first-order LP-duality stationarity
     `(M z + q) + Mᵀ z = v + Mᵀ u` (`u, v ≥ 0`, `(M z + q)ᵀ u = 0`, `zᵀ v = 0`) yields
     `zᵀ w + uᵀ v + (z - u)ᵀ M (z - u) = 0`, forcing `zᵀ (M z + q) = 0`.
   - **Minimal-Support LCP Circuit Theorem (`exists_minimalSupport_monotoneLCP`,
     `minimalSupport_monotoneLCP_homogeneous_zero`, `minimalSupport_monotoneLCP_circuit_unique`)**:
     in the homogenized LCP subspace `W = {(z, M z + α q)}`, every minimal-combined-support solution
     spans a 1-dimensional circuit on its support.
   - **Mangasarian's Polyhedral Solution-Set Theorem (`mangasarian_monotoneLCP_gap_decomp`,
     `mangasarian_monotoneLCP_polyhedral_iff`, `monotoneLCPSolution_convex_comb`)**: given one
     solution `zStar`, `MonotoneLCPSolution M q z` is equivalent to the linear system
     `0 ≤ z ∧ 0 ≤ M z + q ∧ zᵀ (M zStar + q) = 0 ∧ zStarᵀ (M z + q) = 0 ∧ (M + Mᵀ)(z - zStar) = 0`.

3. **Reciprocal Scaling, Midpoint Conflict Exclusion, and Shifted Rotated-SOCP Perspective Pricing
   (`RotatedConePerspectivePricing.lean`)**:
   - Exact invariance of `slotGap` under paired-slot reciprocal scaling (`slotGap_reciprocalScale`).
   - **Midpoint Label-Conflict Exclusion (`midpoint_excludes_conflicting_labels`,
     `labelParams_satisfy_midpoint_bound`, `Lemma \ref{lem:mid}`)**: verified over arbitrary
     ordered fields `K` and instantiated at `H = 2^{100 N^2}`, `ε = H^{-10}`, `η = H^{-1}` (`N ≥ 1`).
   - **Square-Root-Free Convexity, Gap Control, Perturbation Completeness, and Exact Perspective
     Bijection (`inShiftedRotatedCone_convex_comb`, `shiftedRotatedCone_gap_le`,
     `shiftedRotatedCone_of_approx_solution`, `rotatedCone_perspective_iff`)** for the shifted
     rotated second-order cone `\eqref{eq:rot}` and its bounded-polyhedron convex-QP perspective
     transformation `s = (λ + ε)⁻¹`, `ξ̄ = s • ξ`.

4. **AVI, Convex QP, and Lorentz Conic Reductions (`QuadraticReductionsAndLorentzCones.lean`)**:
   - **Ordered-Field `AVI ↔ KKT` and Block Monotone LCP Reduction (`avi_iff_exists_kkt`,
     `aviBlockMatrix_isMonotone`, `avi_kkt_of_blockMonotoneLCP`, `blockMonotoneLCP_of_avi_kkt`,
     `exists_avi_iff_exists_blockMonotoneLCP`)**.
   - **Ordered-Field `Convex QP Global Optimality ↔ AVI ↔ KKT` (`convexQP_optimal_iff_avi`,
     `convexQP_optimal_iff_exists_kkt`)** and **Frank–Wolfe Recession-Ray vs. Dual-Decomposition
     Global Lower-Bound Alternative (`frank_wolfe_quadratic_alternative`,
     `qpObjective_unbounded_of_recessionRay`, `qpObjective_lower_bound_of_decomposition`)**.
   - **Lorentz Zero-RHS Linear Collapse and Positive-RHS Perspective Equivalence
     (`lorentz_zero_rhs_iff`, `lorentz_positive_perspective_iff`)** together with the **Two-Lorentz
     `x = √2` Radical Necessity Theorem (`twoLorentz_real_iff_eq_sqrt_two`,
     `twoLorentz_no_rational_witness`)**.

5. **Uniform `OrderedFieldRAM` Specifications, Rank Extension Invariance, Carathéodory KKT
   Sparsification, and Ordered-Field Trace Descent (`SpecificationsAndTransfer.lean`,
   `Questions.lean`)**:
   - Matrix-rank invariance `(A.map f).rank = A.rank` across ordered-field embeddings
     (`matrix_rank_map`), Carathéodory active-row KKT multiplier sparsification to at most `d`
     constraints (`caratheodory_kkt_multiplier_sparsification`), certificate mutual exclusion and
     optimality soundness (`affineVIOutput_soundness`, `convexQPOutput_soundness`), end-to-end
     `1 × 1` `OrderedFieldRAM` execution verification (`solve1x1LP_correct`,
     `start_rational_scalarBound_witness`), and extension-field trace descent
     (`orderedFieldLP_descent_of_extension`, `orderedFieldMonotoneLCP_descent_of_extension`,
     `orderedFieldAffineVI_descent_of_extension`, `orderedFieldConvexQP_descent_of_extension`).

## Multi-Turn Campaign Relay Roadmap (Stages 2–5)

* **Stage 2 — Division-Free Arithmetic, Newton-Identity Determinant, and Extremal Price Game Engine
  (`TruthMines/Core/Optimization/`)**:
  Distill the division-free integer/field-pair linear algebra (Newton-identity `k! det M`, bordered
  minor pivoting, Cramer basis recovery) and the deterministic extremal price game engine
  (`Theorem 3.1` / `\ref{thm:prices}`).
* **Stage 3 — Online Basis Calibration and Real-Closure / Tarski Ordered-Field Transfer
  (`StronglyPolynomialOrderedFieldLPQuestion`)**:
  Distill online reciprocal-scaling calibration (`Theorem 2.1` / `\ref{thm:cal}`) and complete the
  uniform `OrderedFieldRAM` real and arbitrary-ordered-field LP feasibility and optimization proofs
  (`StronglyPolynomialOrderedFieldLPFeasibility`, `StronglyPolynomialRealLPFeasibility`,
  `StronglyPolynomialRealLPOptimization`).
* **Stage 4 — Bit-Polynomial Short-Data Convex QP Label Oracle and Uniform Monotone LCP RAM
  Compiler (`StronglyPolynomialMonotoneLCPQuestion`)**:
  Compile the perspective rotated-SOCP label oracle (`rotatedCone_perspective_iff`) on short
  rational calibrated bases via bit-polynomial ellipsoid/interior-point convex QP and connect price
  demands + LP zero-pattern recovery to settle `Theorem 6.1` (`StronglyPolynomialRationalMonotoneLCP`,
  `StronglyPolynomialRealMonotoneLCP`, `StronglyPolynomialOrderedFieldMonotoneLCP`).
* **Stage 5 — Uniform RAM Compilers for AVI, General Convex QP, and Lorentz Feasibility
  (`StronglyPolynomialRealAffineVIQuestion`, `StronglyPolynomialConvexQPQuestion`,
  `StronglyPolynomialRealSingleLorentzQuestion`)**:
  Compile our proved Stage-1 reductions (`aviBlockMatrix`, `frank_wolfe_quadratic_alternative`,
  `lorentz_positive_perspective_iff`) into uniform `OrderedFieldRAM` programs calling the Stage-3 LP
  and Stage-4 Monotone LCP subroutines to close all five `@[open_question]` targets.

## Verification

- `lake build TruthMines.StronglyPolynomialConvexOptimization.Questions`
- `python3 -E -B tools/verify_lean.py --compiled --require-compiled --allow-no-theorems TruthMines/Core/Optimization/*.lean TruthMines/StronglyPolynomialConvexOptimization/*.lean`
- `python3 -E -B -O tools/check_submission.py --diff upstream/main --run-verifiers`

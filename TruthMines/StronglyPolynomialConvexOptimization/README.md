# Strongly Polynomial Convex Optimization and Ordered-Field Linear Programming (`TruthMines.StronglyPolynomialConvexOptimization`)

Multi-stage pure-kernel Lean 4 formalization of the unformalized flagship theorems from the
November 24, 2026 preprint [*Strongly polynomial linear programming*](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Strongly-polynomial-linear-programming-November-24-2026)
(`openai/math` commit `0a7d702b`, Apache-2.0).

In `openai/math`, the Lean formalization covers only rational (`ℚ`) linear programming
(`strongly_polynomial_feasibility` and `strongly_polynomial_optimization`), leaving
`StronglyPolynomialOrderedFieldFeasibility` unproved at the end of `Specification.lean` and leaving
all of Section 6 (`quadratic.tex`: Monotone LCP, Monotone Affine Variational Inequalities, General
Convex Quadratic Programming, and Single Lorentz / Second-Order Cone Feasibility) completely
unformalized (`0` Lean files). This package formalizes those remaining theorems in the exact uniform
`OrderedFieldRAM` execution model (`Program`, `Trace`, dimension-polynomial step bounds
`polyBound c e (...)`, and rational intermediate bit-length bounds `scalarBound` in `totalBits`),
matching the five `@[open_question]` declarations in `Questions.lean`:

1. **`StronglyPolynomialMonotoneLCPQuestion` (`Theorem 6.1` / `\ref{thm:lcp}`)**: uniform
   `OrderedFieldRAM` solvability of Monotone LCP (`z ≥ 0, w = M z + q ≥ 0, zᵀ w = 0` for
   `M + Mᵀ ⪰ 0`) in `poly(N)` steps over `ℚ` (with polynomial intermediate bit-length bounds), over
   `ℝ`, and over every ordered field `K : Type`.
2. **`StronglyPolynomialConvexQPQuestion` (`Corollary 6.2(2)` / `\ref{cor:qp}`)**: uniform
   `OrderedFieldRAM` solvability of General Convex Quadratic Programming
   `min {(1/2) xᵀ G x + cᵀ x : A x ≤ b}` (`G` symmetric positive semidefinite) in `poly(m + d)`
   steps over `ℚ` (with polynomial intermediate bit-length bounds), over `ℝ`, and over every
   ordered field `K : Type` — **now unconditionally reduced via a verified uniform `OrderedFieldRAM`
   compiler (`convexQPQuestion_of_lp_and_monotoneLCPQuestions`)** to
   `StronglyPolynomialOrderedFieldLPQuestion` and `StronglyPolynomialMonotoneLCPQuestion`.
3. **`StronglyPolynomialAffineVIQuestion` (`Corollary 6.2(1)` / `\ref{cor:qp}`)**: uniform
   `OrderedFieldRAM` solvability of Monotone Affine Variational Inequalities on polyhedra
   `P = {x ∈ K^d : A x ≤ b}` in `poly(m + d)` steps over `ℚ` (with polynomial intermediate
   bit-length bounds), over `ℝ`, and over every ordered field `K : Type` — **now unconditionally
   reduced via a verified uniform `OrderedFieldRAM` compiler
   (`aviQuestion_of_monotoneLCPQuestion`)** to `StronglyPolynomialMonotoneLCPQuestion`.
4. **`StronglyPolynomialRealSingleLorentzQuestion` (`Corollary 6.3` / `\ref{cor:lor}`)**: uniform
   `OrderedFieldRAM` decidability and primal witness construction for real linear inequalities
   together with a single Lorentz / second-order cone constraint `‖F x + f₀‖₂ ≤ hᵀ x + h₀` in
   `poly(m + k + d)` steps over `ℝ`. (For multiple proportional-Hessian Lorentz constraints, we
   additionally formalize the closing remark of `quadratic.tex` §6.3 via
   `twoLorentz_real_iff_eq_sqrt_two` and `twoLorentz_no_rational_witness`, proving that rational
   inputs can force irrational quadratic-radical witnesses such as `x = √2`.)
5. **`StronglyPolynomialOrderedFieldLPQuestion` (`Theorem 1.1` & `Corollary 1.2` / Smale's 9th
   Problem)**: uniform `OrderedFieldRAM` linear feasibility `A x ≤ b` over `ℚ` (with polynomial
   intermediate bit-length bounds), over `ℝ`, and over every ordered field `K : Type` (with
   normalized `(rank A + 1)`-sparse Farkas certificates), together with uniform strongly polynomial
   linear optimization `max {cᵀ x : A x ≤ b}` over `ℝ` and every ordered field `K : Type`.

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
* `TruthMines/Core/Optimization/StructuredRAMCompiler.lean`: Structured `Block` imperative DSL and
  `Program` compiler (`Op`, `Cond`, `Block`, `Block.Eval`, `Block.compile`, `forLoop`, `clear`),
  relocatable code layout (`CodeAt`, `Layout`), even/odd register-bank subroutine isolation and
  trace simulation (`Call.pack`, `Call.oddFrame`, `Call.simulate_execution`), tape address-footprint
  bounds (`Footprint`, `trace_footprint`, `Frame.addrPowConst`, `Frame.clearEvenBank`), and reduced
  rational bit-length arithmetic (`ratBits_neg`, `ratBits_sub_le`, `polyBound_comp_le`,
  `start_allData_ratBits`).

## Settled Modules — Stages 1 & 2 (`0 sorry`, `0` warnings)

1. **Monotone Matrix Calculus, Congruence Weighted-SOS Factorization, and Extension Persistence
   (`MonotoneMatricesAndCongruence.lean`)**:
   - Equivalence of `IsMonotoneMatrix M` (`∀ v, 0 ≤ vᵀ M v`) with positive semidefiniteness of
     `M + Mᵀ` (`isMonotoneMatrix_iff_symmPart`), isotropic kernel characterization
     `vᵀ M v = 0 ↔ (M + Mᵀ) v = 0` (`monotone_quadForm_eq_zero_iff`), convexity of `v ↦ vᵀ M v`
     (`monotone_quadForm_convex`), and square-root-free symmetric-PSD cross bound
     (`symm_psd_cross_le`).
   - **Lagrange–Sylvester Congruence Weighted-SOS Factorization (`isSymm_weighted_sos_of_psd`)**
     over arbitrary ordered fields `K` (`S = Cᵀ * Matrix.diagonal d * C` with `0 ≤ d`) and
     **Universal Ordered-Field Persistence of Matrix Monotonicity (`isMonotoneMatrix_map_iff`)**.

2. **Monotone Linear Complementarity Theory (`MonotoneComplementarity.lean`)**:
   - Coordinatewise complementarity (`monotoneLCPSolution_iff_coordwise`), dual certificate mutual
     exclusion (`monotoneLCP_certificate_excludes_linearFeasible`,
     `monotoneLCP_certificate_excludes_solution`), and ordered-field linear-feasibility dichotomy
     (`monotoneLCP_linearFeasible_or_certificate`).
   - **Cottle's Quadratic-Stationarity Theorem (`cottle_stationarity_identity`,
     `cottle_lcp_of_stationarity`)**, **Minimal-Support LCP Homogenized Circuit Uniqueness and
     Nonzero 1D Circuit Line for `q ≠ 0` (`minimalSupport_monotoneLCP_circuit_unique`,
     `minimalSupport_monotoneLCP_circuit_line`, `lcpPair_ne_zero_of_q_ne_zero`)**, and
     **Mangasarian's Exact Polyhedral Characterization (`mangasarian_monotoneLCP_polyhedral_iff`,
     `monotoneLCPSolution_convex_comb`)**.

3. **Reciprocal Scaling, Midpoint Conflict Exclusion, and Constrained Rotated-SOCP Perspective QP
   (`RotatedConePerspectivePricing.lean`)**:
   - Exact invariance of `slotGap` under paired-slot reciprocal scaling (`slotGap_reciprocalScale`)
     and **Midpoint Label-Conflict Exclusion (`midpoint_excludes_conflicting_labels`,
     `labelParams_satisfy_midpoint_bound`)** at `H = 2^{100 N^2}`, `ε = H^{-10}`, `η = H^{-1}`.
   - **Shifted Rotated-Cone Convexity and Full Constrained Label-Test Perspective Equivalence
     (`inShiftedRotatedCone_convex_comb`, `rotatedCone_perspective_iff`, `InLabelTestCandidate`,
     `InLabelTestPerspectiveQP`, `zero_not_inLabelTestCandidate`,
     `inLabelTestCandidate_convex_comb`, `inLabelTestPerspectiveQP_bounded`,
     `labelTestCandidate_perspective_iff`)**: incorporates all row-combination box inequalities
     `-ε ≤ (ξ B)_s ≤ 2`, coordinate bounds `‖ξ‖_∞ ≤ H`, and the positive-slot label demand
     `(ξ B)_{i+} ≥ 1/4` into an explicitly bounded polyhedron single-quadratic-inequality convex QP.

4. **AVI, Convex QP, Closed-Polyhedron Three-Regime Single-Lorentz Reduction, and `√2` Radical
   Necessity (`QuadraticReductionsAndLorentzCones.lean`)**:
   - **Ordered-Field `AVI ↔ KKT ↔ Block Monotone LCP` (`avi_iff_exists_kkt`,
     `aviBlockMatrix_isMonotone`, `avi_kkt_of_blockMonotoneLCP`, `blockMonotoneLCP_of_avi_kkt`,
     `exists_avi_iff_exists_blockMonotoneLCP`)**, **`Convex QP Global Optimality ↔ AVI ↔ KKT`
     (`convexQP_optimal_iff_avi`, `convexQP_optimal_iff_exists_kkt`)**, **Frank–Wolfe Recession-Ray
     Dichotomy (`frank_wolfe_quadratic_alternative`)**, and exclusion of block-LCP infeasibility
     certificates when feasible and ray-free
     (`aviBlockLCP_no_certificate_of_feasible_no_recessionRay`).
   - **Closed-Polyhedron Three-Regime Single-Lorentz Reduction
     (`lorentz_zero_rhs_iff`, `lorentz_positive_perspective_iff`,
     `lorentz_strictly_below_one_interpolate`, `lorentz_boundary_unique_image`,
     `lorentz_closedPolyhedron_reduction_iff`)**: resolves the strict-positivity boundary `s > 0`
     on the closed homogenized slice `InClosedLorentzSlice` by interpolating with an `s₁ > 0` point
     when `min < 1` and by unique-image linear feasibility `F y + s f₀ = F y_* + s_* f₀`, `s > 0`
     when `min = 1`.
   - **Two-Lorentz `x = √2` Radical Witness Necessity (`twoLorentz_real_iff_eq_sqrt_two`,
     `twoLorentz_no_rational_witness`)**.

5. **Uniform `OrderedFieldRAM` Specifications and Step-Bound-Preserving Trace Descent
   (`SpecificationsAndTransfer.lean`)**:
   - Matrix-rank extension invariance (`matrix_rank_map`), Carathéodory KKT multiplier
     sparsification (`caratheodory_kkt_multiplier_sparsification`), soundness theorems
     (`affineVIOutput_soundness`, `convexQPOutput_soundness`), end-to-end `1 × 1` `OrderedFieldRAM`
     solver (`solve1x1LP_correct`), and **step-bound-preserving (`k` / `k ≤ B`) ordered-field trace
     descent (`orderedFieldLP_descent_of_extension`,
     `orderedFieldMonotoneLCP_descent_of_extension`, `orderedFieldAffineVI_descent_of_extension`,
     `orderedFieldConvexQP_descent_of_extension`)**.

6. **Stage-2 Uniform `OrderedFieldRAM` Compilers for Monotone AVI and General Convex QP
   (`UniformAVIRAMCompiler.lean`, `UniformConvexQPRAMCompiler.lean`, `Questions.lean`)**:
   - **`compileAVIFromMonotoneLCP`**: compiles any Monotone LCP `Program` into a single
     dimension-independent `OrderedFieldRAM` program assembling `(aviBlockMatrix A G, aviBlockVec c b)`
     in the even register bank, running the Monotone LCP subroutine via `Call.subroutine` while preserving
     caller metadata in odd registers, and unpacking either `x = u - v` and `μ` (`tag = 0`) or the
     dual infeasibility certificate (`tag = 1`), proving
     `stronglyPolynomial{OrderedField,Real,Rational}AffineVI_of_monotoneLCP` and
     `aviQuestion_of_monotoneLCPQuestion` with explicit `O((m + d)^4 + T_LCP(2d + m))` step bounds
     and polynomial rational `scalarBound` guarantees.
   - **`compileConvexQP`**: compiles any LP feasibility `Program` and Monotone LCP
     `Program` into a three-call uniform `OrderedFieldRAM` program executing (i) initial feasibility
     `A x ≤ b` (exporting a Farkas certificate on `tag = 0` if infeasible), (ii) Frank–Wolfe
     recession-ray LP `A dir ≤ 0 ∧ G dir = 0 ∧ cᵀ dir ≤ -1` (exporting `(x₀, dir)` on `tag = 2` if
     unbounded, after dynamically clearing the subroutine's `Footprint`-bounded even-bank workspace
     via `Frame.addrPowConst` + `Frame.clearEvenBank`), and (iii) block Monotone LCP assembly and
     primal-KKT extraction (`tag = 1`, mathematically excluding the impossible block-LCP certificate
     branch via `aviBlockLCP_no_certificate_of_feasible_no_recessionRay`), proving
     `stronglyPolynomial{OrderedField,Real,Rational}ConvexQP_of_lp_and_monotoneLCP` and
     `convexQPQuestion_of_lp_and_monotoneLCPQuestions`.

## Remaining Campaign Relay Roadmap (Stages 3–4)

* **Stage 3 — Uniform `OrderedFieldRAM` Single-Lorentz Compiler (`Corollary 6.3`) and Ordered-Field
  LP Engine (`Theorem 1.1` / `Corollary 1.2`)**:
  Compile `lorentz_closedPolyhedron_reduction_iff` and `lorentz_zero_rhs_iff` into a uniform
  `OrderedFieldRAM` program reducing `StronglyPolynomialRealSingleLorentzQuestion` to LP + Convex
  QP, and distill division-free linear algebra, the extremal price game (`Theorem 3.1`), online
  basis calibration (`Theorem 2.1`), and Tarski/real-closure ordered-field transfer to prove
  `StronglyPolynomialOrderedFieldLPQuestion`.
* **Stage 4 — Short-Data Rotated-SOCP Label Oracle and Uniform Monotone LCP Solver (`Theorem 6.1`)**:
  Compile the bounded-polyhedron perspective convex-QP label test
  (`labelTestCandidate_perspective_iff`) on calibrated short rational bases together with price-game
  slot demands and Mangasarian/LP support recovery to prove
  `StronglyPolynomialMonotoneLCPQuestion` (and thereby close `StronglyPolynomialAffineVIQuestion`,
  `StronglyPolynomialConvexQPQuestion`, and `StronglyPolynomialRealSingleLorentzQuestion`).

## Verification

- `lake build TruthMines.StronglyPolynomialConvexOptimization.Questions`
- `python3 -E -B tools/verify_lean.py --compiled --require-compiled --allow-no-theorems TruthMines/Core/Optimization/*.lean TruthMines/StronglyPolynomialConvexOptimization/*.lean`
- `python3 -E -B -O tools/check_submission.py --diff upstream/main --run-verifiers --verifier-timeout 60`

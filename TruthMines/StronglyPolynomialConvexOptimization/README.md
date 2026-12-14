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
   `poly(m + k + d)` steps over `ℝ` — **now unconditionally reduced over `ℝ`, over `ℚ` with
   polynomial intermediate bit bounds, and over every ordered field `K : Type` via a verified
   four-call uniform `OrderedFieldRAM` compiler
   (`singleLorentzQuestion_of_lp_and_monotoneLCPQuestions`)** to
   `StronglyPolynomialOrderedFieldLPQuestion` and `StronglyPolynomialMonotoneLCPQuestion`. (For
   multiple proportional-Hessian Lorentz constraints, we additionally formalize the closing remark
   of `quadratic.tex` §6.3 via `twoLorentz_real_iff_eq_sqrt_two` and
   `twoLorentz_no_rational_witness`, proving that rational inputs can force irrational
   quadratic-radical witnesses such as `x = √2`.)
5. **`StronglyPolynomialOrderedFieldLPQuestion` (`Theorem 1.1` & `Corollary 1.2` / Smale's 9th
   Problem)**: uniform `OrderedFieldRAM` linear feasibility `A x ≤ b` over `ℚ` (with polynomial
   intermediate bit-length bounds), over `ℝ`, and over every ordered field `K : Type` (with
   normalized `(rank A + 1)`-sparse Farkas certificates), together with uniform strongly polynomial
   linear optimization `max {cᵀ x : A x ≤ b}` over `ℝ` and every ordered field `K : Type` — **whose
   `Corollary 1.2` linear optimization clauses over `ℚ`, `ℝ`, and all ordered fields `K` are now
   unconditionally compiled from `Theorem 1.1` linear feasibility via `compileLPOptimization`
   (`orderedFieldLPQuestion_and_rationalOpt_of_lpFeasibility`)**.

Through `allFiveQuestions_of_lpFeasibility_and_monotoneLCP` (`0 sorry`), **all five `@[open_question]`
targets in `Questions.lean` reduce unconditionally via verified uniform `OrderedFieldRAM` bytecode
compilers to the two core feasibility solvers**: LP Feasibility (`Theorem 1.1`) and Monotone LCP
(`Theorem 6.1`).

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
* `TruthMines/Core/Optimization/EliminationAndCircuitRecovery.lean`: Division-free tabulated Bird
  determinant (`determinant`, `determinant_eq`, `gram_det_ne_zero`), single-pass Gram column-basis
  scan (`columnBasis`, `columnBasis_spec`, `columnBasis_length`), Cramer's-rule rectangular linear
  system solver over arbitrary ordered fields (`solve`, `solve_sound`, `solve_complete`,
  `solve_none_iff`), minimal-support circuit line reduction (`supportSlice`,
  `exists_witness_support_line`, `exists_witness_supportSlice_finrank_one`), `(n - 1)`-query greedy
  coordinate deletion (`deleteCoordinates_spec`, `witness_line_in_pred_queries`), restart-resilient
  learner-service epoch composition (`runEpoch_spec`, `restart_recovery`, `combined_step_bound`),
  complementary primal/dual subspace basis construction (`Presentation`, `complementary_basis_spec`),
  and `(m + 1)`-query ordered-field LP oracle-to-witness reduction (`solveLP`, `solveLP_spec`,
  `solveLP_service_bound`).
* `TruthMines/Core/Optimization/UniformDeterminantRAM.lean`: Single fixed dimension-independent
  `OrderedFieldRAM` Bird determinant program (`uniformDetProgram`, `uniformDetBlock`) with static
  address-write footprint tracking (`AddressWrites`, `Block.Eval.address_frame_of_list`), Cramer
  reduced-fraction height bounds (`cramer_reduced_height`, `rational_det_bits`,
  `rational_minor_bits`), and polynomial intermediate Bird-stage bit bounds (`birdRegister_bits`,
  `detRegisterBits`), evaluating `A.det` in `≤ polyBound 2050 7 n` steps over every ordered field
  `K : Type` (`uniformDetProgram_orderedField`) while maintaining
  `scalarBound (polyBound 11 4 (totalBits (matrixEntries A)))` over `ℚ`
  (`uniformDetProgram_rational`).
* `TruthMines/Core/Optimization/UniformLinearSolverRAM.lean`: Single fixed dimension-independent
  `OrderedFieldRAM` rectangular linear-system solver (`uniformSolveProgram`) combining dense
  dot-product & rectangular table loops (`Dense.dotBlock`, `uniformTableBlock`,
  `uniformRowProductBlock`), Bird-cofactor Gram inversion (`uniformGramInversePhase`,
  `gram_inverse_bits`), fixed-order masked-Gram rank scanning (`maskGram`,
  `uniformBasisScan`, `uniformRowBasisProgram`), and augmented canonical recovery
  (`augmented_basis`, `augmented_recovery`, `fixedSolve_eq_solve`) to compute
  `Elimination.solve A b` in `≤ polyBound 772000 9 (d + m)` steps over every ordered field `K : Type`
  (`uniformSolveProgram_orderedField_polyBound`) with
  `scalarBound (polyBound 560 6 (totalBits input))` over `ℚ`
  (`uniformSolveProgram_stronglyPolynomial_polyBound`), together with ordered-field orthant-vertex
  extraction and cubic-bit rational primal/Farkas LP witness theorems
  (`exists_orthant_tight_submatrix`, `exists_small_rat_feasible`, `exists_lp_point_polynomial_bits`,
  `exists_short_normalized_certificate`, `exists_short_feasibility_output`).
* `TruthMines/Core/Algebra/RealClosed/ArtinSchreierAndRolle.lean` &
  `TruthMines/Core/Algebra/RealClosed/QuantifierElimination.lean` (100% original Lean 4):
  Pure-kernel `IsRealClosed` typeclass, `Real.instIsRealClosed : IsRealClosed ℝ`, Emil Artin's
  Sylow-2 Galois irreducible degree-`≤ 2` classification, universe-preserving Artin–Schreier real
  closure (`exists_realClosed_ordered_extension`), algebraic intermediate value & Rolle theorems,
  Cohen–Hörmander parametric sign-table quantifier elimination
  (`OrderedRingFormula.eliminateQuantifiers`, `OrderedRingFormula.holds_iff_eliminateQuantifiers`),
  and Tarski's transfer principle (`OrderedRingFormula.holds_zero_iff_real`).
* `TruthMines/Core/Optimization/OrderedFieldRAMTransfer.lean` (100% original Lean 4):
  Determinant-minor characterization of matrix rank (`le_rank_iff_exists_submatrix_det_ne_zero`),
  positive-denominator symbolic rational expressions (`SymFrac`), bounded-step symbolic
  `OrderedFieldRAM` unrolling (`unrollProgram`, `treeAccepts_unrollProgram_iff`), and universal
  first-order `ℝ ↔ IsRealClosed` semantic transfer
  (`orderedFieldRAM_semantic_transfer_real_to_realClosed`).

## Settled Modules — Stages 1–6a (`0 sorry`, `0` warnings)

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

   - **Calibrated Basis Complementarity Decomposition and Perspective QP Label-Conflict Exclusion
     (`CalibratedLabelingAndUniformity.lean`)**: constructs `basisGapMatrix B` and
     `basisGapLinear B` directly from the `(N + 1) × 2N` calibrated paired-slot basis `B`
     (`slotGap_rowComb_eq`), proves `slotGap (rowComb B ξ) ≤ H⁻¹` on the slot-agnostic
     midpoint-closed base set `InCalibratedBaseCandidate B δ H ε` for every basis with
     `|B_{r, s}| ≤ 3` at `H = 2^{100 N^2}, ε = H^{-10}` (`calibrated_basis_slotGap_le`), and
     combines `midpoint_excludes_conflicting_labels` with `signedSlotCandidate_perspective_iff` to
     prove `calibrated_perspectiveQP_excludes_conflicting_labels`: no index `i : Fin N` can pass
     both the `+` and `-` perspective convex-QP label tests.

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

   - **Deterministic Halting Trace Uniqueness & Single-Program Simultaneous Specifications
     (`CalibratedLabelingAndUniformity.lean`)**: following `openai/math`'s `Specification.lean`
     (lines 58–83), each `StronglyPolynomial{Rational,Real,OrderedField}*` predicate quantifies
     `∃ p` per clause; `CalibratedLabelingAndUniformity.lean` additionally proves deterministic
     halting trace uniqueness (`trace_unique_of_halted`) and defines `UniformSingleProgram*`
     quantifying **one single `Program` and step bound `(c, e)`** outside both `∀ (K : Type) ...`
     and rational `scalarBound`, proving single-program preservation across all four compilers
     (`uniformSingleProgramAllDownstream_of_lp_and_monotoneLCP`,
     `allFiveQuestions_of_uniformSingleProgram_lp_and_lcp`).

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

7. **Stage-3 Uniform `OrderedFieldRAM` Compilers for LP Optimization (`Corollary 1.2`) and
   Single-Lorentz / Second-Order Cone Feasibility (`Corollary 6.3`)
   (`UniformLPOptimizationRAMCompiler.lean`, `UniformSingleLorentzRAMCompiler.lean`,
   `Questions.lean`)**:
   - **`compileLPOptimization`**: compiles any LP feasibility `Program` into a two-call uniform
     `OrderedFieldRAM` linear optimization program executing (i) primal feasibility `A x ≤ b`
     (returning `tag = 0` with a Farkas certificate `y ≥ 0, Aᵀ y = 0, bᵀ y = -1` if infeasible) and
     (ii) strong-duality primal-dual saddle feasibility `A x ≤ b ∧ Aᵀ y = c ∧ -Aᵀ y ≤ -c ∧
     bᵀ y - cᵀ x ≤ 0 ∧ y ≥ 0` (exporting `(x, y, cᵀ x)` on `tag = 1` if optimal, or extracting a
     normalized primal recession ray `A v ≤ 0, cᵀ v = 1` from the saddle Farkas certificate and
     exporting `(x₀, v)` on `tag = 2` if unbounded), proving
     `stronglyPolynomial{OrderedField,Real,Rational}LPOptimization_of_feasibility` and
     `orderedFieldLPQuestion_and_rationalOpt_of_lpFeasibility` with explicit `poly(m + d)` step
     bounds and polynomial rational intermediate `scalarBound` guarantees.
   - **`compileSingleLorentz`**: compiles any LP feasibility `Program`, LP optimization `Program`,
     and Monotone AVI `Program` into a four-call uniform `OrderedFieldRAM` single-Lorentz decision
     and primal witness construction program executing (i) zero-denominator LP feasibility
     `A x ≤ b ∧ F x + f₀ = 0 ∧ hᵀ x + h₀ = 0`, (ii) homogenized closed-slice `s`-maximization LP
     optimization on `lorAugMatrix` (extracting an `s₁ > 0` slice witness `w₁` from either optimal
     `tag = 1` or ray `tag = 2`, or proving infeasibility when `max s ≤ 0`), (iii) closed-slice
     norm-squared minimization `min {‖u‖² : w ∈ lorAug}` via `pAVI` (`lorDiagG`), reconstructing a
     primal witness by convex boundary interpolation `(1 - θ) w_* + θ w₁` when `v_* < 1 < v₁` or
     perspective scaling `y / s` when `v ≤ 1, s > 0`, proving infeasibility when `v_* > 1`, and
     (iv) unique-image boundary LP optimization on `lorBdryMatrix` (`u = u_*`) when `v_* = 1` and
     `s_* = 0`, proving `stronglyPolynomial{OrderedField,Real,Rational}SingleLorentzFeasibility_of_lp_and_monotoneLCP`,
     `singleLorentzQuestion_of_lp_and_monotoneLCPQuestions`, and
     `allFiveQuestions_of_lpFeasibility_and_monotoneLCP`.

8. **Stage-4a & Stage-4b Calibrated Monotone LCP Label Exactness, Two-LP Support Recovery, and
   Uniform Three-Call `OrderedFieldRAM` Compiler (`MonotoneLCPSupportRecovery.lean`,
   `EliminationAndCircuitRecovery.lean`, `UniformMonotoneLCPRAMCompiler.lean`)**:
   - **Canonical & Calibrated Paired-Slot LCP Basis (`lcpPairedBasis`, `calibratedLCPTrueBasis`,
     `basisGapMatrix_calibratedLCPTrueBasis_isMonotone`)**: embeds `{(z, M z + α q)}` into the
     `(N + 1) × 2N` paired-slot basis representation and proves monotonicity of `basisGapMatrix B_*`
     under arbitrary invertible lower-block row operations and positive paired-slot reciprocal
     scalings.
   - **Unconditional `H^{-50}` Perturbation PSD & Exact Perspective Convex-QP Label Consistency
     (`calibrated_approx_basis_psd_shift`, `calibrated_lcp_circuit_candidate`,
     `calibrated_lcp_label_exact`)**: proves `basisGapMatrix B + H^{-50} I ⪰ 0` and `‖B‖_∞ ≤ 3`
     whenever `‖B - B_*‖_∞ ≤ H^{-100}` at `H = 2^{100 N^2}`, proves containment of scaled normalized
     minimal-support LCP solution circuits in `InCalibratedBaseCandidate B (H^{-50}) H (H^{-10})`,
     and proves exact equivalence between positive-slot perspective convex-QP feasibility and
     `h = +1` at any surplus-maximizing pair.
   - **Two-LP + Price-Sign Support Recovery & Farkas Sign-Oracle Extension Invariance
     (`lcpLinearMatrix`, `lcpSignRestrictedMatrix`, `lpFeasible_exists_map_iff`,
     `lpFeasible_signRestricted_iff_signSeparation`, `monotoneLCPSignOracleOutput_map_iff`,
     `orderedFieldMonotoneLCPSignOracle_descent_of_extension`)**: proves Farkas invariance of LP
     feasibility across arbitrary strictly monotone ordered-field extensions `f : K →+* L`, deduces
     universal extension invariance and step-bound-preserving trace descent for
     `MonotoneLCPSignOracleOutput`, and bounds rational input bit sizes via
     `totalBits_lcpLinear_le` and `totalBits_lcpSignRestricted_le`.
   - **Uniform Three-Call `OrderedFieldRAM` Compiler (`compileMonotoneLCPFromSignOracle`,
     `compileMonotoneLCPFromSignOracle_trace`, `compileMonotoneLCPFromSignOracle_orderedField`,
     `compileMonotoneLCPFromSignOracle_rational`,
     `uniformSingleProgramMonotoneLCP_of_lpFeasibility_and_signOracle`,
     `allFiveQuestions_of_lpFeasibility_and_lcpSignOracle`)**: compiles any uniform LP feasibility
     `Program` (`Theorem 1.1`) and sign-separating price oracle `Program` (`quadratic.tex` §6.2)
     into a single uniform `OrderedFieldRAM.Program` solving Monotone LCP over `ℚ` (with polynomial
     intermediate `scalarBound`), `ℝ`, and every ordered field `K : Type`, reducing all five
     `@[open_question]` targets in `Questions.lean` to `Theorem 1.1` LP Feasibility and
     `MonotoneLCPSignOracle`.

9. **Stage-5a Uniform Bird Determinant & Rectangular Linear-System Solver RAM Engine and
   Polynomial-Bit Polyhedral Witnesses (`UniformDeterminantRAM.lean`,
   `UniformLinearSolverRAM.lean`, `Questions.lean`)**:
   - **`uniformDetProgram`**: single fixed `OrderedFieldRAM.Program` evaluating `A.det` for any
     `n × n` matrix in `≤ polyBound 2050 7 n` steps over every ordered field `K : Type` while
     maintaining `scalarBound (polyBound 11 4 (totalBits (matrixEntries A)))` over `ℚ`.
   - **`uniformSolveProgram`**: single fixed `OrderedFieldRAM.Program` computing
     `Elimination.solve A b` for arbitrary rectangular `m × d` linear systems via masked-Gram
     basis scanning and Bird-cofactor Gram inversion in `≤ polyBound 772000 9 (d + m)` steps over
     every ordered field `K : Type` while maintaining `scalarBound (polyBound 560 6 (totalBits input))`
     over `ℚ`.
   - **Ordered-Field Polyhedral Vertices & Cubic-Bit Rational LP Witnesses**: proves orthant-cut
     vertex extraction over arbitrary ordered fields (`exists_orthant_tight_submatrix`),
     ordered-field-to-`ℚ` linear feasibility descent (`exists_lp_point_polynomial_bits`), and the
     explicit `3 + 2 * (L² + (L + 1)(L + 2)L)` bit-size primal/sparse-Farkas witness dichotomy
     (`exists_short_feasibility_output`).

10. **Stage-6a Artin–Schreier Real Closure, Cohen–Hörmander Quantifier Elimination, and Universal
    `ℝ ↔ OrderedField` `OrderedFieldRAM` Transfer (`ArtinSchreierAndRolle.lean`,
    `QuantifierElimination.lean`, `OrderedFieldRAMTransfer.lean`,
    `RealToOrderedFieldTransfer.lean`, `Questions.lean`)**:
    - **Program-Preserving `ℝ ↔ ∀ K : Type` Equivalences**: proves that the *exact same*
      `OrderedFieldRAM.Program` and step-bound pair `(c, e)` solves LP Feasibility (`Theorem 1.1`),
      Monotone LCP (`Theorem 6.1`), or Monotone LCP sign separation over every ordered field
      `K : Type` if and only if it does so over `ℝ`
      (`stronglyPolynomialOrderedFieldLPFeasibility_iff_real`,
      `stronglyPolynomialOrderedFieldMonotoneLCP_iff_real`,
      `stronglyPolynomialOrderedFieldMonotoneLCPSignOracle_iff_real`).
    - **Single-Program `ℝ` + `ℚ`-Bit-Bound Synthesis**: proves
      `uniformSingleProgramLPFeasibility_of_real_and_rationalBits`,
      `uniformSingleProgramMonotoneLCPSignOracle_of_real_and_rationalBits`,
      `uniformSingleProgramMonotoneLCP_of_real_and_rationalBits`, and
      `allFiveQuestions_of_real_and_rational_lpFeasibility_and_lcpSignOracle`, unconditionally
      reducing all five `@[open_question]` ordered-field targets in `Questions.lean` to
      `ℝ`-correctness and `ℚ` intermediate bit-length bounds (`lp.tex` §2.4, `quadratic.tex` §6.3).

## Remaining Campaign Relay Roadmap (Stages 5b–6b: Core Pricing & Calibration Engines)

* **Stage 5b — Monotone Price-Game Sign Oracle (`Theorem 6.1`)**:
  Compile the calibrated bounded-polyhedron perspective convex-QP label test
  (`signedSlotCandidate_perspective_iff`, `calibrated_perspectiveQP_excludes_conflicting_labels`)
  on short rational bases `B` (`|B_{r, s}| ≤ 3`, total rational input bit-length `poly(N)` at
  `H = 2^{100 N^2}, ε = H^{-10}`) together with price-game slot demands
  (`UniformSingleProgramMonotoneLCPSignOracle`, completely non-circular and independent of
  `StronglyPolynomialMonotoneLCP` and `compileConvexQP`), closing
  `StronglyPolynomialMonotoneLCPQuestion` modulo `Theorem 1.1` via
  `monotoneLCPQuestion_of_lpFeasibility_and_signOracle`.
* **Stage 6b — Real & Rational LP Feasibility Engine (`Theorem 1.1`)**:
  Distill the extremal price game (`Theorem 3.1`), online basis calibration & minor-log proxy
  compression (`Theorem 2.1`, `Theorem 8.1`), and combine with our settled Stage-6a
  `uniformSingleProgramLPFeasibility_of_real_and_rationalBits` transfer theorem to prove
  `UniformSingleProgramLPFeasibility`, unconditionally closing all five `@[open_question]`
  targets via `allFiveQuestions_of_uniformSingleProgram_lp_and_lcpSignOracle`.

## Verification

- `lake build TruthMines.StronglyPolynomialConvexOptimization.Questions`
- `python3 -E -B tools/verify_lean.py --compiled --require-compiled --allow-no-theorems TruthMines/Core/Algebra/RealClosed/*.lean TruthMines/Core/Optimization/*.lean TruthMines/StronglyPolynomialConvexOptimization/*.lean`
- `python3 -E -B -O tools/check_submission.py --diff upstream/main --run-verifiers --verifier-timeout 60`

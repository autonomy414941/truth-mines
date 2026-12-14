import TruthMines.Frontier
import TruthMines.Core.Optimization.UniformLinearSolverRAM
import TruthMines.StronglyPolynomialConvexOptimization.RealToOrderedFieldTransfer

/-!
# Named Questions and Frontier for Strongly Polynomial Convex Optimization and Ordered-Field LP

Formalizes in Lean 4 the uniform `OrderedFieldRAM` open targets from the November 24, 2026
preprint *Strongly polynomial linear programming* (`openai/math` commit `0a7d702b`; Section 1 over
`ℚ`, `ℝ`, and arbitrary ordered fields `K : Type`, together with Section 6 `Theorem 6.1`,
`Corollary 6.2`, and `Corollary 6.3`), alongside our pure-kernel Stage-1 structural,
convex-analytic, calibrated label-conflict exclusion, reduction, and trace-descent theorems and our
Stages 2–3 uniform `OrderedFieldRAM` subroutine compilers (`UniformAVIRAMCompiler.lean`,
`UniformConvexQPRAMCompiler.lean`, `UniformLPOptimizationRAMCompiler.lean`,
`UniformSingleLorentzRAMCompiler.lean`, and `CalibratedLabelingAndUniformity.lean`):

* **Upstream `Specification.lean` Alignment and Single-Program Uniformity**:
  - In `openai/math` (`OAI/Optimization/LinearProgramming/Specification.lean`, lines 58–83), only
    rational LP (`StronglyPolynomialFeasibility` and `StronglyPolynomialOptimization`) is proved,
    while `StronglyPolynomialOrderedFieldFeasibility` is stated at the end of `Specification.lean`
    with its own outer `∃ p` quantifier and left unproved, and all of Section 6 (`Theorem 6.1`,
    `Corollary 6.2(1)–(2)`, `Corollary 6.3`) is completely unformalized.
  - Following `Specification.lean`, each `StronglyPolynomial{Rational,Real,OrderedField}*` clause
    in the five `@[open_question]` definitions below quantifies `∃ (p : Program) (c e : Nat)` at
    the clause level (`StronglyPolynomialOrderedField*` already quantifies a single `p, c, e`
    ahead of `∀ (K : Type) ...`). In addition, `CalibratedLabelingAndUniformity.lean` defines the
    strengthened single-program predicates `UniformSingleProgram*` quantifying **one single
    `Program` and `(c, e)`** simultaneously across both `∀ (K : Type) ...` and rational
    intermediate `scalarBound`, proves deterministic halting trace uniqueness
    (`trace_unique_of_halted`), and proves that all four compilers preserve single-program
    uniformity (`uniformSingleProgramAllDownstream_of_lp_and_monotoneLCP`,
    `allFiveQuestions_of_uniformSingleProgram_lp_and_lcp`).
* **Non-Circularity of the Calibrated Rotated-SOCP Label Oracle (`quadratic.tex` §6.2)**:
  - In `quadratic.tex` §6.2, the calibrated paired-slot basis `B` is maintained over `ℚ` with
    short rational bit-length `poly(N)` (`|B_{r, s}| ≤ 3`). Consequently, the bounded-polyhedron
    single-quadratic-inequality perspective convex QP `InSignedSlotPerspectiveQP B (H^{-50}) H ε`
    at `H = 2^{100 N^2}, ε = H^{-10}` (`calibrated_perspectiveQP_excludes_conflicting_labels`) has
    total rational input bit-length `poly(N)` and is solved inside `Theorem 6.1` by a
    **bit-polynomial** rational convex-QP / cutting-plane subroutine (`poly(N, bitSize) = poly(N)`),
    with **zero circular dependency** on `StronglyPolynomialMonotoneLCP` or `compileConvexQP`.

* **Open Flagship Formalization Targets (`@[open_question]`)**:
  - `StronglyPolynomialMonotoneLCPQuestion` (`Theorem 6.1` / `\ref{thm:lcp}` over `ℚ` with
    polynomial intermediate bit bounds, over `ℝ`, and over every ordered field `K : Type`).
  - `StronglyPolynomialConvexQPQuestion` (`Corollary 6.2(2)` / `\ref{cor:qp}` over `ℚ` with
    polynomial intermediate bit bounds, over `ℝ`, and over every ordered field `K : Type` —
    unconditionally compiled from `StronglyPolynomialOrderedFieldLPQuestion` and
    `StronglyPolynomialMonotoneLCPQuestion` via `convexQPQuestion_of_lp_and_monotoneLCPQuestions`).
  - `StronglyPolynomialAffineVIQuestion` (`Corollary 6.2(1)` / `\ref{cor:qp}` over `ℚ` with
    polynomial intermediate bit bounds, over `ℝ`, and over every ordered field `K : Type` —
    unconditionally compiled from `StronglyPolynomialMonotoneLCPQuestion` via
    `aviQuestion_of_monotoneLCPQuestion`).
  - `StronglyPolynomialRealSingleLorentzQuestion` (`Corollary 6.3` / `\ref{cor:lor}` single-Lorentz
    decision and witness construction over `ℝ` — unconditionally compiled over `ℝ`, `ℚ` with
    polynomial intermediate bit bounds, and every ordered field `K : Type` from
    `StronglyPolynomialOrderedFieldLPQuestion` and `StronglyPolynomialMonotoneLCPQuestion` via
    `singleLorentzQuestion_of_lp_and_monotoneLCPQuestions`).
  - `StronglyPolynomialOrderedFieldLPQuestion` (`Theorem 1.1` / `Corollary 1.2` / Smale's 9th
    Problem over `ℚ` with polynomial intermediate bit bounds, over `ℝ`, and over arbitrary ordered
    fields `K : Type` — whose `Corollary 1.2` linear optimization clauses over `ℚ`, `ℝ`, and all
    ordered fields `K` are unconditionally compiled from `Theorem 1.1` linear feasibility via
    `orderedFieldLPQuestion_and_rationalOpt_of_lpFeasibility`).

Through `allFiveQuestions_of_lpFeasibility_and_monotoneLCP`, all five `@[open_question]` targets
reduce unconditionally via verified uniform `OrderedFieldRAM` compilers (`0 sorry`) to the two core
feasibility engines: LP Feasibility (`Theorem 1.1`) and Monotone LCP (`Theorem 6.1`).
-/

set_option autoImplicit false

open scoped Matrix
open TruthMines.Core.Optimization.OrderedFieldRAM

namespace TruthMines.StronglyPolynomialConvexOptimization

/-- **Flagship Target 1 — Strongly Polynomial Monotone Linear Complementarity (`Theorem 6.1`)**:
Deterministic strongly polynomial uniform `OrderedFieldRAM` solvability of the monotone linear
complementarity problem `z ≥ 0, w = M z + q ≥ 0, zᵀ w = 0` (`M + Mᵀ ⪰ 0`) over `ℚ` (with polynomial
intermediate bit bounds), over `ℝ`, and over every ordered field `K : Type`. -/
@[open_question, search_keys "strongly polynomial" "monotone linear complementarity" "monotone LCP"
  "rotated second-order cone" "Cottle" "OrderedFieldRAM"]
def StronglyPolynomialMonotoneLCPQuestion : Prop :=
  StronglyPolynomialRationalMonotoneLCP ∧
    StronglyPolynomialRealMonotoneLCP ∧
    StronglyPolynomialOrderedFieldMonotoneLCP

/-- **Flagship Target 2 — Strongly Polynomial General Convex Quadratic Programming
(`Corollary 6.2(2)`)**:
Deterministic strongly polynomial uniform `OrderedFieldRAM` solvability of general convex quadratic
programming `min {(1/2) xᵀ G x + cᵀ x : A x ≤ b}` (`G` symmetric positive semidefinite) over `ℚ`
(with polynomial intermediate bit bounds), over `ℝ`, and over every ordered field `K : Type`,
returning an exact primal-KKT optimal pair, Farkas infeasibility certificate, or quadratic recession
ray. -/
@[open_question, search_keys "strongly polynomial" "convex quadratic programming" "convex QP"
  "Kozlov Tarasov Khachiyan" "Vavasis" "Smale ninth problem"]
def StronglyPolynomialConvexQPQuestion : Prop :=
  StronglyPolynomialRationalConvexQP ∧
    StronglyPolynomialRealConvexQP ∧
    StronglyPolynomialOrderedFieldConvexQP

/-- **Flagship Target 3 — Strongly Polynomial Monotone Affine Variational Inequalities
(`Corollary 6.2(1)`)**:
Deterministic strongly polynomial uniform `OrderedFieldRAM` solvability of monotone affine
variational inequalities `(G x + c)ᵀ (x' - x) ≥ 0` (`∀ x' ∈ P`) on polyhedra
`P = {x ∈ K^d : A x ≤ b}` over `ℚ` (with polynomial intermediate bit bounds), over `ℝ`, and over
every ordered field `K : Type`. -/
@[open_question, search_keys "strongly polynomial" "affine variational inequality" "monotone AVI"
  "polyhedral variational inequality"]
def StronglyPolynomialAffineVIQuestion : Prop :=
  StronglyPolynomialRationalAffineVI ∧
    StronglyPolynomialRealAffineVI ∧
    StronglyPolynomialOrderedFieldAffineVI

/-- **Flagship Target 4 — Strongly Polynomial Real Single Lorentz / Second-Order Cone Feasibility
(`Corollary 6.3`)**:
Deterministic strongly polynomial uniform `OrderedFieldRAM` decidability and witness construction
for real linear inequalities together with a single Lorentz constraint `‖F x + f₀‖₂ ≤ hᵀ x + h₀`
over `ℝ`. -/
@[open_question, search_keys "strongly polynomial" "Lorentz cone" "second-order cone feasibility"
  "SOCP feasibility" "perspective transformation"]
def StronglyPolynomialRealSingleLorentzQuestion : Prop :=
  StronglyPolynomialRealSingleLorentzFeasibility

/-- **Flagship Target 5 — Smale's 9th Problem over `ℚ`, `ℝ`, and Arbitrary Ordered Fields
(`Theorem 1.1` and `Corollary 1.2`)**:
Deterministic strongly polynomial uniform `OrderedFieldRAM` linear feasibility `A x ≤ b` over `ℚ`
(with polynomial intermediate bit bounds), over `ℝ`, and over every ordered field `K : Type` (with
normalized `(rank A + 1)`-sparse Farkas certificates), together with uniform strongly polynomial
linear optimization `max {cᵀ x : A x ≤ b}` over `ℝ` and every ordered field `K : Type`. -/
@[open_question, search_keys "Smale 9th problem" "Smale ninth problem"
  "strongly polynomial linear programming" "real linear programming" "ordered field transfer"]
def StronglyPolynomialOrderedFieldLPQuestion : Prop :=
  StronglyPolynomialRationalLPFeasibility ∧
    StronglyPolynomialOrderedFieldLPFeasibility ∧
    StronglyPolynomialRealLPFeasibility ∧
    StronglyPolynomialRealLPOptimization ∧
    StronglyPolynomialOrderedFieldLPOptimization

/-! ## Settled Stages 2–3 Uniform `OrderedFieldRAM` Compiler Reductions between Flagship Targets -/

/-- **Proved Uniform `OrderedFieldRAM` Compiler Reduction (`Corollary 6.2(1)`)**:
Any strongly polynomial uniform `OrderedFieldRAM` solver for `StronglyPolynomialMonotoneLCPQuestion`
compiles directly (via `compileAVIFromMonotoneLCP`) into a strongly polynomial uniform
`OrderedFieldRAM` solver for `StronglyPolynomialAffineVIQuestion` over `ℚ` (with polynomial
intermediate bit bounds), over `ℝ`, and over every ordered field `K : Type`. -/
theorem aviQuestion_of_monotoneLCPQuestion
    (hLCP : StronglyPolynomialMonotoneLCPQuestion) :
    StronglyPolynomialAffineVIQuestion :=
  ⟨stronglyPolynomialRationalAffineVI_of_monotoneLCP hLCP.1,
    stronglyPolynomialRealAffineVI_of_monotoneLCP hLCP.2.1,
    stronglyPolynomialOrderedFieldAffineVI_of_monotoneLCP hLCP.2.2⟩

/-- **Proved Uniform `OrderedFieldRAM` Compiler Reduction (`Corollary 6.2(2)`)**:
Any strongly polynomial uniform `OrderedFieldRAM` solvers for
`StronglyPolynomialOrderedFieldLPQuestion` and `StronglyPolynomialMonotoneLCPQuestion` compile
directly (via `compileConvexQP`, executing initial feasibility LP, Frank–Wolfe recession-ray LP,
dynamic even-bank clearing, and block Monotone LCP KKT assembly) into a single strongly polynomial
uniform `OrderedFieldRAM` solver for `StronglyPolynomialConvexQPQuestion` over `ℚ` (with polynomial
intermediate bit bounds), over `ℝ`, and over every ordered field `K : Type`. -/
theorem convexQPQuestion_of_lp_and_monotoneLCPQuestions
    (hLP : StronglyPolynomialOrderedFieldLPQuestion)
    (hLCP : StronglyPolynomialMonotoneLCPQuestion) :
    StronglyPolynomialConvexQPQuestion :=
  ⟨stronglyPolynomialRationalConvexQP_of_lp_and_monotoneLCP hLP.1 hLCP.1,
    stronglyPolynomialRealConvexQP_of_lp_and_monotoneLCP hLP.2.2.1 hLCP.2.1,
    stronglyPolynomialOrderedFieldConvexQP_of_lp_and_monotoneLCP hLP.2.1 hLCP.2.2⟩

/-- **Proved Uniform `OrderedFieldRAM` Compiler Reduction (`Corollary 1.2`)**:
Any strongly polynomial uniform `OrderedFieldRAM` linear feasibility solver (`Theorem 1.1` over `ℚ`
with polynomial intermediate bit bounds and over arbitrary ordered fields `K : Type`) compiles
directly (via `compileLPOptimization`, executing primal feasibility `A x ≤ b`, strong-duality
primal-dual saddle feasibility, and normalized recession-ray extraction) into the full
`StronglyPolynomialOrderedFieldLPQuestion` together with
`StronglyPolynomialRationalLPOptimization`. -/
theorem orderedFieldLPQuestion_and_rationalOpt_of_lpFeasibility
    (hRatLP : StronglyPolynomialRationalLPFeasibility)
    (hOrdLP : StronglyPolynomialOrderedFieldLPFeasibility) :
    StronglyPolynomialOrderedFieldLPQuestion ∧
      StronglyPolynomialRationalLPOptimization := by
  have hRealLP : StronglyPolynomialRealLPFeasibility :=
    stronglyPolynomialRealLPFeasibility_of_orderedField hOrdLP
  exact
    ⟨⟨hRatLP, hOrdLP, hRealLP,
      stronglyPolynomialRealLPOptimization_of_feasibility hRealLP,
      stronglyPolynomialOrderedFieldLPOptimization_of_feasibility hOrdLP⟩,
      stronglyPolynomialRationalLPOptimization_of_feasibility hRatLP⟩

/-- **Proved Uniform `OrderedFieldRAM` Compiler Reduction (`Corollary 6.3`)**:
Any strongly polynomial uniform `OrderedFieldRAM` solvers for
`StronglyPolynomialOrderedFieldLPQuestion` and `StronglyPolynomialMonotoneLCPQuestion` compile
directly (via `compileSingleLorentz`, executing zero-denominator LP feasibility, augmented slice
`s`-maximization LP optimization, perspective slice norm-squared minimization via `compileAVI`,
convex boundary interpolation / perspective scaling, and unique-image boundary LP optimization)
into a single strongly polynomial uniform `OrderedFieldRAM` single-Lorentz decision and witness
construction solver over `ℝ` (`StronglyPolynomialRealSingleLorentzQuestion`), over every ordered
field `K : Type`, and over `ℚ` with polynomial intermediate bit bounds. -/
theorem singleLorentzQuestion_of_lp_and_monotoneLCPQuestions
    (hLP : StronglyPolynomialOrderedFieldLPQuestion)
    (hLCP : StronglyPolynomialMonotoneLCPQuestion) :
    StronglyPolynomialRealSingleLorentzQuestion ∧
      StronglyPolynomialOrderedFieldSingleLorentzFeasibility ∧
      StronglyPolynomialRationalSingleLorentzFeasibility :=
  ⟨stronglyPolynomialRealSingleLorentzFeasibility_of_lp_and_monotoneLCP hLP.2.2.1 hLCP.2.1,
    stronglyPolynomialOrderedFieldSingleLorentzFeasibility_of_lp_and_monotoneLCP hLP.2.1 hLCP.2.2,
    stronglyPolynomialRationalSingleLorentzFeasibility_of_lp_and_monotoneLCP hLP.1 hLCP.1⟩

/-- **Master Uniform `OrderedFieldRAM` Compiler Reduction across All Five Flagship Targets**:
Reduces all five `@[open_question]` flagship targets in `Questions.lean` (`Theorem 6.1`,
`Corollary 6.2(2)`, `Corollary 6.2(1)`, `Corollary 6.3`, and `Theorem 1.1` + `Corollary 1.2`)
unconditionally via verified uniform `OrderedFieldRAM` compilers (`compileLPOptimization`,
`compileAVIFromMonotoneLCP`, `compileConvexQP`, and `compileSingleLorentz`) to the two core
feasibility engines: LP Feasibility (`Theorem 1.1` over `ℚ` and ordered fields `K`) and Monotone
LCP (`Theorem 6.1` over `ℚ` and ordered fields `K`). -/
theorem allFiveQuestions_of_lpFeasibility_and_monotoneLCP
    (hRatLP : StronglyPolynomialRationalLPFeasibility)
    (hOrdLP : StronglyPolynomialOrderedFieldLPFeasibility)
    (hRatLCP : StronglyPolynomialRationalMonotoneLCP)
    (hOrdLCP : StronglyPolynomialOrderedFieldMonotoneLCP) :
    StronglyPolynomialMonotoneLCPQuestion ∧
      StronglyPolynomialConvexQPQuestion ∧
      StronglyPolynomialAffineVIQuestion ∧
      StronglyPolynomialRealSingleLorentzQuestion ∧
      StronglyPolynomialOrderedFieldLPQuestion := by
  have hLPQ : StronglyPolynomialOrderedFieldLPQuestion :=
    (orderedFieldLPQuestion_and_rationalOpt_of_lpFeasibility hRatLP hOrdLP).1
  have hLCPQ : StronglyPolynomialMonotoneLCPQuestion :=
    ⟨hRatLCP, stronglyPolynomialRealMonotoneLCP_of_orderedField hOrdLCP, hOrdLCP⟩
  exact
    ⟨hLCPQ,
      convexQPQuestion_of_lp_and_monotoneLCPQuestions hLPQ hLCPQ,
      aviQuestion_of_monotoneLCPQuestion hLCPQ,
      (singleLorentzQuestion_of_lp_and_monotoneLCPQuestions hLPQ hLCPQ).1,
      hLPQ⟩

/-- **Single-Program Master Compiler Reduction across All Five Flagship Targets**:
Given single simultaneously ordered-field and rational-bit-bounded `Program`s for LP Feasibility
(`UniformSingleProgramLPFeasibility`, `Theorem 1.1`) and Monotone LCP
(`UniformSingleProgramMonotoneLCP`, `Theorem 6.1`), all four downstream problem classes admit
single simultaneously ordered-field and rational-bit-bounded `Program`s AND all five
`@[open_question]` flagship targets hold. -/
theorem allFiveQuestions_of_uniformSingleProgram_lp_and_lcp
    (hLP : UniformSingleProgramLPFeasibility)
    (hLCP : UniformSingleProgramMonotoneLCP) :
    (UniformSingleProgramLPOptimization ∧
      UniformSingleProgramAffineVI ∧
      UniformSingleProgramConvexQP ∧
      UniformSingleProgramSingleLorentzFeasibility) ∧
    (StronglyPolynomialMonotoneLCPQuestion ∧
      StronglyPolynomialConvexQPQuestion ∧
      StronglyPolynomialAffineVIQuestion ∧
      StronglyPolynomialRealSingleLorentzQuestion ∧
      StronglyPolynomialOrderedFieldLPQuestion) := by
  obtain ⟨hRatLP, hOrdLP⟩ := uniformSingleProgramLPFeasibility_to_specs hLP
  obtain ⟨hRatLCP, hOrdLCP⟩ := uniformSingleProgramMonotoneLCP_to_specs hLCP
  exact ⟨uniformSingleProgramAllDownstream_of_lp_and_monotoneLCP hLP hLCP,
    allFiveQuestions_of_lpFeasibility_and_monotoneLCP hRatLP hOrdLP hRatLCP hOrdLCP⟩

/-- **Proved Uniform `OrderedFieldRAM` Compiler Reduction (`Theorem 6.1`)**:
Any strongly polynomial uniform `OrderedFieldRAM` solvers for LP Feasibility (`Theorem 1.1`) and
Monotone LCP sign separation (`quadratic.tex` §6.2) compile directly (via
`compileMonotoneLCPFromSignOracle`, executing fast nonnegative-`q` exit, `2N × N` linear
feasibility / dual certificate extraction, dynamic even-bank clearing, `pSign` sign separation, and
`3N × N` sign-restricted support recovery) into `StronglyPolynomialMonotoneLCPQuestion` over `ℚ`
(with polynomial intermediate bit bounds), over `ℝ`, and over every ordered field `K : Type`. -/
theorem monotoneLCPQuestion_of_lpFeasibility_and_signOracle
    (hRatLP : StronglyPolynomialRationalLPFeasibility)
    (hOrdLP : StronglyPolynomialOrderedFieldLPFeasibility)
    (hRatSign : StronglyPolynomialRationalMonotoneLCPSignOracle)
    (hOrdSign : StronglyPolynomialOrderedFieldMonotoneLCPSignOracle) :
    StronglyPolynomialMonotoneLCPQuestion := by
  have hOrdLCP : StronglyPolynomialOrderedFieldMonotoneLCP :=
    stronglyPolynomialOrderedFieldMonotoneLCP_of_lpFeasibility_and_signOracle hOrdLP hOrdSign
  exact
    ⟨stronglyPolynomialRationalMonotoneLCP_of_lpFeasibility_and_signOracle hRatLP hRatSign,
      stronglyPolynomialRealMonotoneLCP_of_orderedField hOrdLCP,
      hOrdLCP⟩

/-- **Stage-4b Master Uniform `OrderedFieldRAM` Compiler Reduction across All Five Flagship Targets**:
Reduces all five `@[open_question]` flagship targets in `Questions.lean` unconditionally via
verified uniform `OrderedFieldRAM` bytecode compilers (`compileMonotoneLCPFromSignOracle`,
`compileLPOptimization`, `compileAVIFromMonotoneLCP`, `compileConvexQP`, and
`compileSingleLorentz`) to LP Feasibility (`Theorem 1.1`) and the Monotone LCP sign-separating
price oracle (`quadratic.tex` §6.2). -/
theorem allFiveQuestions_of_lpFeasibility_and_lcpSignOracle
    (hRatLP : StronglyPolynomialRationalLPFeasibility)
    (hOrdLP : StronglyPolynomialOrderedFieldLPFeasibility)
    (hRatSign : StronglyPolynomialRationalMonotoneLCPSignOracle)
    (hOrdSign : StronglyPolynomialOrderedFieldMonotoneLCPSignOracle) :
    StronglyPolynomialMonotoneLCPQuestion ∧
      StronglyPolynomialConvexQPQuestion ∧
      StronglyPolynomialAffineVIQuestion ∧
      StronglyPolynomialRealSingleLorentzQuestion ∧
      StronglyPolynomialOrderedFieldLPQuestion := by
  have hLCPQ := monotoneLCPQuestion_of_lpFeasibility_and_signOracle hRatLP hOrdLP hRatSign hOrdSign
  exact allFiveQuestions_of_lpFeasibility_and_monotoneLCP hRatLP hOrdLP hLCPQ.1 hLCPQ.2.2

/-- **Single-Program Stage-4b Master Compiler Reduction across All Five Flagship Targets**:
Given single simultaneously ordered-field and rational-bit-bounded `Program`s for LP Feasibility
(`UniformSingleProgramLPFeasibility`, `Theorem 1.1`) and Monotone LCP sign separation
(`UniformSingleProgramMonotoneLCPSignOracle`), all downstream problem classes (including Monotone
LCP) admit single simultaneously ordered-field and rational-bit-bounded `Program`s AND all five
`@[open_question]` flagship targets hold. -/
theorem allFiveQuestions_of_uniformSingleProgram_lp_and_lcpSignOracle
    (hLP : UniformSingleProgramLPFeasibility)
    (hSign : UniformSingleProgramMonotoneLCPSignOracle) :
    (UniformSingleProgramMonotoneLCP ∧
      UniformSingleProgramLPOptimization ∧
      UniformSingleProgramAffineVI ∧
      UniformSingleProgramConvexQP ∧
      UniformSingleProgramSingleLorentzFeasibility) ∧
    (StronglyPolynomialMonotoneLCPQuestion ∧
      StronglyPolynomialConvexQPQuestion ∧
      StronglyPolynomialAffineVIQuestion ∧
      StronglyPolynomialRealSingleLorentzQuestion ∧
      StronglyPolynomialOrderedFieldLPQuestion) := by
  have hLCP : UniformSingleProgramMonotoneLCP :=
    uniformSingleProgramMonotoneLCP_of_lpFeasibility_and_signOracle hLP hSign
  have hAll := allFiveQuestions_of_uniformSingleProgram_lp_and_lcp hLP hLCP
  exact ⟨⟨hLCP, hAll.1⟩, hAll.2⟩

/-! ## Comprehensive Summary of Settled Stage-1 Structural & Stage-2 Uniform RAM Theorems -/

/-- Summary conjunction witnessing the principal Stage-1 structural, convex-analytic, reduction,
and step-bound-preserving field-descent theorems together with the Stage-2 uniform
`OrderedFieldRAM` compiler reductions over arbitrary ordered fields `K : Type`:
1. Lagrange–Sylvester congruence weighted-SOS factorization (`isSymm_weighted_sos_of_psd`) and
   strictly monotone extension persistence of matrix monotonicity (`isMonotoneMatrix_map_iff`),
2. Nonzero 1-dimensional homogenized circuit generation for minimal-support monotone LCP solutions
   when `q ≠ 0` (`minimalSupport_monotoneLCP_circuit_line`) and Mangasarian's exact polyhedral
   characterization (`mangasarian_monotoneLCP_polyhedral_iff`),
3. Full constrained box-and-threshold perspective convex-QP equivalence
   (`labelTestCandidate_perspective_iff`),
4. Ordered-field `Convex QP Global Optimality ↔ AVI ↔ KKT` and Block Monotone LCP equivalence
   (`convexQP_optimal_iff_avi`, `convexQP_optimal_iff_exists_kkt`,
   `exists_avi_iff_exists_blockMonotoneLCP`) together with the Frank–Wolfe quadratic recession-ray
   vs. global lower-bound alternative (`frank_wolfe_quadratic_alternative`),
5. Complete closed-polyhedron three-regime single-Lorentz reduction
   (`lorentz_closedPolyhedron_reduction_iff`) and two-Lorentz `x = √2` quadratic-radical necessity
   (`twoLorentz_real_iff_eq_sqrt_two`, `twoLorentz_no_rational_witness`),
6. Step-bound-preserving extension-field `OrderedFieldRAM` trace descent for LP, Monotone LCP,
   Monotone AVI, and General Convex QP,
7. Uniform `OrderedFieldRAM` compilers `aviQuestion_of_monotoneLCPQuestion` and
   `convexQPQuestion_of_lp_and_monotoneLCPQuestions`. -/
theorem stage1_and_stage2_backbone_verified :
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (N : Nat)
      (S : Matrix (Fin N) (Fin N) K),
      S.IsSymm → IsMonotoneMatrix S →
      ∃ (d : Fin N → K) (C : Matrix (Fin N) (Fin N) K),
        0 ≤ d ∧ S = C.transpose * Matrix.diagonal d * C) ∧
    (∀ (K L : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [Field L] [LinearOrder L] [IsStrictOrderedRing L]
      (f : K →+* L), StrictMono f → ∀ (N : Nat) (M : Matrix (Fin N) (Fin N) K),
      IsMonotoneMatrix (M.map f) ↔ IsMonotoneMatrix M) ∧
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (N : Nat)
      (M : Matrix (Fin N) (Fin N) K) (q z₀ : Fin N → K),
      q ≠ 0 → IsMinimalSupportMonotoneLCPSolution M q z₀ →
      lcpPair (K := K) M q (z₀, 1) ≠ 0 ∧
        ∀ (z : Fin N → K) (α : K),
          Function.support (lcpPair (K := K) M q (z, α)) ⊆
            Function.support (lcpPair (K := K) M q (z₀, 1)) →
          z = α • z₀ ∧ lcpPair (K := K) M q (z, α) = α • lcpPair (K := K) M q (z₀, 1)) ∧
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (N : Nat)
      (M : Matrix (Fin N) (Fin N) K) (q zStar z : Fin N → K),
      IsMonotoneMatrix M → MonotoneLCPSolution M q zStar →
      (MonotoneLCPSolution M q z ↔
        0 ≤ z ∧ 0 ≤ M *ᵥ z + q ∧
          z ⬝ᵥ (M *ᵥ zStar + q) = 0 ∧
          zStar ⬝ᵥ (M *ᵥ z + q) = 0 ∧
          (M + M.transpose) *ᵥ (z - zStar) = 0)) ∧
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (N : Nat)
      (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K)
      (ATilde : Matrix (Fin N) (Fin N) K) (g : ((Fin N → K) × K) →ₗ[K] K)
      (H ε : K), 0 ≤ H → 0 < ε → ∀ i : Fin N,
      (∃ ξ : (Fin N → K) × K, InLabelTestCandidate B ATilde g H ε i ξ) ↔
        ∃ (ξBar : (Fin N → K) × K) (s : K),
          InLabelTestPerspectiveQP B ATilde g H ε i ξBar s) ∧
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m d : Nat)
      (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
      (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K) (x : Fin d → K),
      G.IsSymm → IsMonotoneMatrix G →
      ((A *ᵥ x ≤ b ∧ ∀ x' : Fin d → K, A *ᵥ x' ≤ b → qpObjective G c x ≤ qpObjective G c x') ↔
        IsAffineVISolution A b G c x) ∧
      ((A *ᵥ x ≤ b ∧ ∀ x' : Fin d → K, A *ᵥ x' ≤ b → qpObjective G c x ≤ qpObjective G c x') ↔
        ∃ μ : Fin m → K, IsAVIKKTPair A b G c x μ) ∧
      ((∃ x' : Fin d → K, IsAffineVISolution A b G c x') ↔
        ∃ z : Fin (d + (d + m)) → K,
          MonotoneLCPSolution (aviBlockMatrix A G) (aviBlockVec c b) z) ∧
      ((∃ dir : Fin d → K, IsQPRecessionRay A G c dir) ∨
        ∃ (v : Fin d → K) (μ : Fin m → K),
          0 ≤ μ ∧ c = G *ᵥ v - A.transpose *ᵥ μ)) ∧
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m k d : Nat)
      (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
      (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
      (yStar y₁ : Fin d → K) (sStar s₁ : K),
      InClosedLorentzSlice A b h h₀ yStar sStar →
      (∀ y' s', InClosedLorentzSlice A b h h₀ y' s' →
        lorentzSliceNormSq F f₀ yStar sStar ≤ lorentzSliceNormSq F f₀ y' s') →
      InClosedLorentzSlice A b h h₀ y₁ s₁ → 0 < s₁ →
      ((∃ x : Fin d → K, SingleLorentzFeasible A b F f₀ h h₀ x ∧ 0 < h ⬝ᵥ x + h₀) ↔
        (lorentzSliceNormSq F f₀ yStar sStar < 1 ∨
          (lorentzSliceNormSq F f₀ yStar sStar = 1 ∧
            ∃ (y : Fin d → K) (s : K),
              0 < s ∧ InClosedLorentzSlice A b h h₀ y s ∧
                F *ᵥ y + s • f₀ = F *ᵥ yStar + sStar • f₀)))) ∧
    ((∃ x : ℝ, TwoLorentzRadicalExample x ∧ x = Real.sqrt 2) ∧
      ¬ ∃ x : ℚ, TwoLorentzRadicalExample x) ∧
    (∀ (K L : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [Field L] [LinearOrder L] [IsStrictOrderedRing L]
      (f : K →+* L), StrictMono f →
      ∀ (p : Program) (N B : Nat)
        (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K),
      IsMonotoneMatrix M →
      (IsMonotoneMatrix (M.map f) →
        ∃ (k : Nat) (u : Fin (k + 1) → State L),
          Trace p (start [N] (lcpInput (M.map f) (f ∘ q))) k u ∧
          k ≤ B ∧ MonotoneLCPOutput (M.map f) (f ∘ q) (u (Fin.last k))) →
      ∃ (k : Nat) (t : Fin (k + 1) → State K),
        Trace p (start [N] (lcpInput M q)) k t ∧
        k ≤ B ∧ MonotoneLCPOutput M q (t (Fin.last k))) ∧
    (StronglyPolynomialMonotoneLCPQuestion → StronglyPolynomialAffineVIQuestion) ∧
    (StronglyPolynomialOrderedFieldLPQuestion →
      StronglyPolynomialMonotoneLCPQuestion →
      StronglyPolynomialConvexQPQuestion) := by
  refine ⟨fun K _ _ _ N S hSymm hPSD => isSymm_weighted_sos_of_psd S hSymm hPSD,
    fun K L _ _ _ _ _ _ f hf N M => isMonotoneMatrix_map_iff f hf M,
    fun K _ _ _ N M q z₀ hq hmin => minimalSupport_monotoneLCP_circuit_line hq hmin,
    fun K _ _ _ N M q zStar z hM hStar => mangasarian_monotoneLCP_polyhedral_iff hM hStar z,
    fun K _ _ _ N B ATilde g H ε hH hε i =>
      labelTestCandidate_perspective_iff B ATilde g hH hε i,
    fun K _ _ _ m d A b G c x hSymm hPSD =>
      ⟨convexQP_optimal_iff_avi A b hSymm hPSD c x,
        convexQP_optimal_iff_exists_kkt A b hSymm hPSD c x,
        exists_avi_iff_exists_blockMonotoneLCP A b G c,
        frank_wolfe_quadratic_alternative A hSymm c⟩,
    fun K _ _ _ m k d A b F f₀ h h₀ yStar y₁ sStar s₁ hStar hmin h₁ hs₁ =>
      lorentz_closedPolyhedron_reduction_iff hStar hmin h₁ hs₁,
    ⟨⟨Real.sqrt 2, (twoLorentz_real_iff_eq_sqrt_two (Real.sqrt 2)).mpr rfl, rfl⟩,
      twoLorentz_no_rational_witness⟩,
    fun K L _ _ _ _ _ _ f hf p N B M q hM hL =>
      orderedFieldMonotoneLCP_descent_of_extension f hf p hM q hL,
    aviQuestion_of_monotoneLCPQuestion,
    convexQPQuestion_of_lp_and_monotoneLCPQuestions⟩

/-- Summary conjunction witnessing the Stage-4a ordered-field division-free elimination,
circuit-line recovery, and calibrated Monotone LCP pricing & two-LP support-recovery theorems:
1. `(m + 1)`-query ordered-field LP oracle-to-witness reduction (`solveLP_spec`),
2. Unconditional `H^{-50}` perturbation positive semidefiniteness of `basisGapMatrix B + H^{-50} I`
   under `‖B - B_*‖_∞ ≤ H^{-100}` (`calibrated_approx_basis_psd_shift`),
3. Exact positive-slot perspective convex-QP label consistency (`calibrated_lcp_label_exact`),
4. Two-LP + price-sign support recovery for Monotone LCP (`monotoneLCP_twoLP_signOracle_reduction`). -/
theorem stage4a_elimination_and_lcp_recovery_verified :
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m d : Nat)
      (decide : TruthMines.Core.Optimization.CircuitRecovery.Presentation K (m + 1) → Bool)
      (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K),
      (∀ u, decide u = true ↔ ∃ x ∈ u.denote, 0 ≤ x ∧ 0 < x 0) →
      let r := TruthMines.Core.Optimization.CircuitRecovery.solveLP decide A b
      r.queries.length = m + 1 ∧
      ((∃ x, r.value = some (.inl x) ∧ A *ᵥ x ≤ b) ∨
        ∃ y, r.value = some (.inr y) ∧ 0 ≤ y ∧ Aᵀ *ᵥ y = 0 ∧ b ⬝ᵥ y = -1 ∧
          (Finset.univ.filter fun j => y j ≠ 0).card ≤ A.rank + 1)) ∧
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (N : Nat),
      1 ≤ N →
      ∀ (BStar B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K),
      IsMonotoneMatrix (basisGapMatrix BStar) →
      (∀ r sl, -2 ≤ BStar r sl ∧ BStar r sl ≤ 2) →
      (∀ r sl,
        let H : K := (2 : K) ^ (100 * N ^ 2);
        -(H⁻¹ ^ 100) ≤ B r sl - BStar r sl ∧ B r sl - BStar r sl ≤ H⁻¹ ^ 100) →
      let H : K := (2 : K) ^ (100 * N ^ 2)
      IsMonotoneMatrix (basisGapMatrix B + (H⁻¹ ^ 50) • (1 : Matrix (Fin N) (Fin N) K))) ∧
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (N : Nat),
      1 ≤ N →
      ∀ (BStar B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K),
      IsMonotoneMatrix (basisGapMatrix BStar) →
      (∀ r sl, -2 ≤ BStar r sl ∧ BStar r sl ≤ 2) →
      (∀ r sl,
        let H : K := (2 : K) ^ (100 * N ^ 2);
        -(H⁻¹ ^ 100) ≤ B r sl - BStar r sl ∧ B r sl - BStar r sl ≤ H⁻¹ ^ 100) →
      ∀ (ξ : (Fin N → K) × K),
      (∀ r : Fin N,
        let H : K := (2 : K) ^ (100 * N ^ 2);
        -H ≤ ξ.1 r ∧ ξ.1 r ≤ H) →
      0 < ξ.2 →
      ξ.2 ≤ (2 : K) ^ (100 * N ^ 2) →
      (∀ sl : Fin N ⊕ Fin N, 0 ≤ rowComb BStar ξ sl ∧ rowComb BStar ξ sl ≤ 1) →
      slotGap (rowComb BStar ξ) = 0 →
      ∀ (i : Fin N) (positiveMax : Bool),
      (1 / 3 : K) ≤ rowComb BStar ξ (if positiveMax then .inl i else .inr i) →
      let H : K := (2 : K) ^ (100 * N ^ 2)
      let ε : K := H⁻¹ ^ 10
      let δ : K := H⁻¹ ^ 50
      (∃ ξBar s₀, InSignedSlotPerspectiveQP B δ H ε (.inl i) ξBar s₀) ↔ positiveMax = true) ∧
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (N : Nat)
      (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K),
      ((∃ z₁, LPFeasible (lcpLinearMatrix M) (lcpLinearRHS q) z₁) ∨
        ∃ y₁, LPCertificate (lcpLinearMatrix M) (lcpLinearRHS q) y₁ ∧
          lcpLinearRHS q ⬝ᵥ y₁ = -1) →
      ((∃ z₁, MonotoneLCPLinearFeasible M q z₁) →
        ∃ z₀ x : Fin N → K,
          MonotoneLCPSolution M q z₀ ∧
          (∀ i : Fin N, 0 < z₀ i → 1 ≤ x i) ∧
          (∀ i : Fin N, 0 < (M *ᵥ z₀ + q) i → x i ≤ -1)) →
      (∃ u : Fin N → K, MonotoneLCPCertificate M q u ∧ q ⬝ᵥ u = -1) ∨
        ∃ σ : Fin N → Bool,
          (∃ z₀, LPFeasible (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ) z₀) ∧
          (¬ ∃ y₂, LPCertificate (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ) y₂) ∧
          ∀ z, LPFeasible (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ) z →
            MonotoneLCPSolution M q z) :=
  ⟨fun _ _ _ _ _ _ decide A b horacle =>
      TruthMines.Core.Optimization.CircuitRecovery.solveLP_spec
        decide A b horacle,
    fun _ _ _ _ _ hN BStar B hPSD hBStar herr =>
      calibrated_approx_basis_psd_shift hN BStar B hPSD hBStar herr,
    fun _ _ _ _ _ hN BStar B hPSD hBStar herr _ hv hlam0 hlamH hbox hgap i pos hsur =>
      calibrated_lcp_label_exact hN BStar B hPSD hBStar herr hv hlam0 hlamH hbox hgap i pos hsur,
    fun _ _ _ _ _ M q hcall1 hprice =>
      monotoneLCP_twoLP_signOracle_reduction M q hcall1 hprice⟩

/-- Summary conjunction witnessing the Stage-4b Farkas ordered-field extension invariance,
sign-oracle trace descent, and uniform three-call `OrderedFieldRAM` Monotone LCP compiler
reductions (`UniformMonotoneLCPRAMCompiler.lean`). -/
theorem stage4b_uniform_monotone_lcp_compiler_verified :
    (∀ (K L : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [Field L] [LinearOrder L] [IsStrictOrderedRing L]
      (f : K →+* L), StrictMono f →
      ∀ (N : Nat) (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) (s : State K),
      MonotoneLCPSignOracleOutput (M.map f) (f ∘ q) (mapState f s) ↔
        MonotoneLCPSignOracleOutput M q s) ∧
    (StronglyPolynomialRationalLPFeasibility →
      StronglyPolynomialOrderedFieldLPFeasibility →
      StronglyPolynomialRationalMonotoneLCPSignOracle →
      StronglyPolynomialOrderedFieldMonotoneLCPSignOracle →
      StronglyPolynomialMonotoneLCPQuestion) ∧
    (UniformSingleProgramLPFeasibility →
      UniformSingleProgramMonotoneLCPSignOracle →
      (UniformSingleProgramMonotoneLCP ∧
        UniformSingleProgramLPOptimization ∧
        UniformSingleProgramAffineVI ∧
        UniformSingleProgramConvexQP ∧
        UniformSingleProgramSingleLorentzFeasibility) ∧
      (StronglyPolynomialMonotoneLCPQuestion ∧
        StronglyPolynomialConvexQPQuestion ∧
        StronglyPolynomialAffineVIQuestion ∧
        StronglyPolynomialRealSingleLorentzQuestion ∧
        StronglyPolynomialOrderedFieldLPQuestion)) :=
  ⟨fun _ _ _ _ _ _ _ _ f hf _ M q s => monotoneLCPSignOracleOutput_map_iff f hf M q s,
    monotoneLCPQuestion_of_lpFeasibility_and_signOracle,
    allFiveQuestions_of_uniformSingleProgram_lp_and_lcpSignOracle⟩

/-- Summary conjunction witnessing the Stage-5a single-program uniform Bird determinant RAM
(`UniformDeterminantRAM.lean`), single-program uniform rectangular linear-system solver RAM
(`UniformLinearSolverRAM.lean`), and ordered-field polyhedral vertex & polynomial bit-length
rational primal/Farkas witness theorems:
1. Single fixed `uniformDetProgram` evaluating `A.det` in `≤ polyBound 2050 7 n` steps over every
   ordered field `K : Type` and maintaining `scalarBound (polyBound 11 4 (totalBits (matrixEntries A)))`
   over `ℚ`,
2. Single fixed `uniformSolveProgram` computing `Elimination.solve A b` for arbitrary rectangular
   `m × d` linear systems in `≤ polyBound 772000 9 (d + m)` steps over every ordered field
   `K : Type` and maintaining `scalarBound (polyBound 560 6 (totalBits input))` over `ℚ`,
3. Ordered-field-to-`ℚ` linear feasibility descent with explicit cubic bit-size bound
   `3 + 2 * (L² + (L + 1)(L + 2)L)` (`exists_lp_point_polynomial_bits`) and sparse normalized
   Farkas witness alternative (`exists_short_feasibility_output`). -/
theorem stage5a_uniform_determinant_and_linear_solver_verified :
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n : Nat)
      (A : Matrix (Fin n) (Fin n) K),
      ∃ (k : Nat) (tr : Fin (k + 1) → State K),
        Trace TruthMines.Core.Optimization.UniformDeterminant.uniformDetProgram
          (start [n] (matrixEntries A)) k tr ∧
        k ≤ polyBound 2050 7 n ∧
        (tr (Fin.last k)).output = some 0 ∧
        (tr (Fin.last k)).data 0 = A.det) ∧
    (∀ (n : Nat) (A : Matrix (Fin n) (Fin n) ℚ),
      let L := totalBits (matrixEntries A)
      ∃ (k : Nat) (tr : Fin (k + 1) → State ℚ),
        Trace TruthMines.Core.Optimization.UniformDeterminant.uniformDetProgram
          (start [n] (matrixEntries A)) k tr ∧
        k ≤ polyBound 2050 7 n ∧
        (∀ i, scalarBound (polyBound 11 4 L) (tr i)) ∧
        (tr (Fin.last k)).output = some 0 ∧
        (tr (Fin.last k)).data 0 = A.det) ∧
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m d : Nat)
      (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K),
      let input := TruthMines.Core.Optimization.UniformLinearSolver.Geometry.encodedGramInput
        (TruthMines.Core.Optimization.Elimination.augmentedRows A b)
      ∃ k ≤ polyBound 772000 9 (d + m), ∃ tr : Fin (k + 1) → State K,
        Trace TruthMines.Core.Optimization.Elimination.uniformSolveProgram
          (start [d + 1, m] input) k tr ∧
        (tr (Fin.last k)).output = some 0 ∧
        TruthMines.Core.Optimization.Elimination.readSolutionFromHeader d
          (tr (Fin.last k)).memory =
          TruthMines.Core.Optimization.Elimination.solve A b) ∧
    (∀ (m d : Nat) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
      let input := TruthMines.Core.Optimization.UniformLinearSolver.Geometry.encodedGramInput
        (TruthMines.Core.Optimization.Elimination.augmentedRows A b)
      let L := totalBits input
      ∃ k ≤ polyBound 772000 9 (d + m), ∃ tr : Fin (k + 1) → State ℚ,
        Trace TruthMines.Core.Optimization.Elimination.uniformSolveProgram
          (start [d + 1, m] input) k tr ∧
        (tr (Fin.last k)).output = some 0 ∧
        TruthMines.Core.Optimization.Elimination.readSolutionFromHeader d
          (tr (Fin.last k)).memory =
          TruthMines.Core.Optimization.Elimination.solve A b ∧
        ∀ i, scalarBound (polyBound 560 6 L) (tr i)) ∧
    (∀ (m d : Nat), 0 < m → ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
      let L := totalBits (TruthMines.Core.Optimization.UniformDeterminant.affineInput A b)
      let bits := 3 + 2 * (L * L + (L + 1) * (L + 2) * L)
      (∃ x : Fin d → ℚ, A *ᵥ x ≤ b ∧ ∀ j, ratBits (x j) ≤ bits) ∨
      (∃ y : Fin m → ℚ, 0 ≤ y ∧ A.transpose *ᵥ y = 0 ∧ b ⬝ᵥ y = -1 ∧
        (Finset.univ.filter fun i => y i ≠ 0).card ≤ A.rank + 1 ∧
        ∀ i, ratBits (y i) ≤ bits)) := by
  refine ⟨fun K _ _ _ n A =>
      TruthMines.Core.Optimization.UniformDeterminant.uniformDetProgram_orderedField A,
    fun n A =>
      TruthMines.Core.Optimization.UniformDeterminant.uniformDetProgram_rational A,
    fun K _ _ _ m d A b => ?_,
    fun m d A b => ?_,
    fun m d hm A b =>
      TruthMines.Core.Optimization.PolyhedralWitnessBits.exists_short_feasibility_output hm A b⟩
  · obtain ⟨k, hk, tr, htr, hout, _, houtH⟩ :=
      TruthMines.Core.Optimization.Elimination.uniformSolveProgram_orderedField_polyBound A b
    exact ⟨k, hk, tr, htr, hout, houtH⟩
  · obtain ⟨k, hk, tr, htr, hout, _, houtH, hbits⟩ :=
      TruthMines.Core.Optimization.Elimination.uniformSolveProgram_stronglyPolynomial_polyBound A b
    exact ⟨k, hk, tr, htr, hout, houtH, hbits⟩

/-- **Stage-6a Master Ordered-Field Transfer Reduction across All Five Flagship Targets
(`lp.tex` §2.4 & `quadratic.tex` §6.3)**:
By Artin–Schreier real closure (`exists_realClosed_ordered_extension`), Cohen–Hörmander quantifier
elimination (`OrderedRingFormula.holds_zero_iff_real`), and bounded-step symbolic `OrderedFieldRAM`
transfer (`RealToOrderedFieldTransfer.lean`), all five `@[open_question]` flagship targets over `ℚ`,
`ℝ`, and arbitrary ordered fields `K : Type` reduce unconditionally to `ℝ` and `ℚ` solvers for LP
Feasibility (`Theorem 1.1`) and Monotone LCP sign separation (`Theorem 6.1`). -/
theorem allFiveQuestions_of_real_and_rational_lpFeasibility_and_lcpSignOracle
    (hRatLP : StronglyPolynomialRationalLPFeasibility)
    (hRealLP : StronglyPolynomialRealLPFeasibility)
    (hRatSign : StronglyPolynomialRationalMonotoneLCPSignOracle)
    (hRealSign : StronglyPolynomialRealMonotoneLCPSignOracle) :
    StronglyPolynomialMonotoneLCPQuestion ∧
      StronglyPolynomialConvexQPQuestion ∧
      StronglyPolynomialAffineVIQuestion ∧
      StronglyPolynomialRealSingleLorentzQuestion ∧
      StronglyPolynomialOrderedFieldLPQuestion :=
  allFiveQuestions_of_lpFeasibility_and_lcpSignOracle hRatLP
    (stronglyPolynomialOrderedFieldLPFeasibility_iff_real.mpr hRealLP)
    hRatSign
    (stronglyPolynomialOrderedFieldMonotoneLCPSignOracle_iff_real.mpr hRealSign)

/-- Summary conjunction witnessing the Stage-6a Artin–Schreier real closure (`IsRealClosed ℝ` and
`exists_realClosed_ordered_extension`), Cohen–Hörmander / Tarski quantifier elimination
(`OrderedRingFormula.holds_zero_iff_real`), bounded-step symbolic `OrderedFieldRAM` unrolling, and
program-preserving `ℝ ↔ OrderedField` equivalences across LP Feasibility, Monotone LCP, and
Monotone LCP sign separation. -/
theorem stage6a_real_closure_qe_and_ordered_field_transfer_verified :
    _root_.IsRealClosed ℝ ∧
    (StronglyPolynomialOrderedFieldLPFeasibility ↔ StronglyPolynomialRealLPFeasibility) ∧
    (StronglyPolynomialOrderedFieldMonotoneLCP ↔ StronglyPolynomialRealMonotoneLCP) ∧
    (StronglyPolynomialOrderedFieldMonotoneLCPSignOracle ↔
      StronglyPolynomialRealMonotoneLCPSignOracle) ∧
    (StronglyPolynomialRationalLPFeasibility →
      StronglyPolynomialRealLPFeasibility →
      StronglyPolynomialRationalMonotoneLCPSignOracle →
      StronglyPolynomialRealMonotoneLCPSignOracle →
      StronglyPolynomialMonotoneLCPQuestion ∧
        StronglyPolynomialConvexQPQuestion ∧
        StronglyPolynomialAffineVIQuestion ∧
        StronglyPolynomialRealSingleLorentzQuestion ∧
        StronglyPolynomialOrderedFieldLPQuestion) :=
  ⟨inferInstance,
    stronglyPolynomialOrderedFieldLPFeasibility_iff_real,
    stronglyPolynomialOrderedFieldMonotoneLCP_iff_real,
    stronglyPolynomialOrderedFieldMonotoneLCPSignOracle_iff_real,
    allFiveQuestions_of_real_and_rational_lpFeasibility_and_lcpSignOracle⟩

end TruthMines.StronglyPolynomialConvexOptimization

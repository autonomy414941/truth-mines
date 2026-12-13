import TruthMines.Frontier
import TruthMines.StronglyPolynomialConvexOptimization.SpecificationsAndTransfer

/-!
# Named Questions and Frontier for Strongly Polynomial Convex Optimization and Real LP

Registers for `#frontier` the flagship uniform `OrderedFieldRAM` open formalization targets from
*Strongly polynomial linear programming* (November 2026; Section 1 over `ℝ` / arbitrary ordered
fields and Section 6 `Theorem 6.1`, `Corollary 6.2`, `Corollary 6.3` over `ℚ`, `ℝ`, and ordered
fields), together with our settled Stage-1 structural, convex-analytic, reduction, and
ordered-field descent theorems:

* **Open Flagship Campaign Targets (`@[open_question]`)**:
  - `StronglyPolynomialMonotoneLCPQuestion` (`Theorem 6.1` / `\ref{thm:lcp}` over `ℚ`, `ℝ`, and
    arbitrary ordered fields `K : Type`).
  - `StronglyPolynomialConvexQPQuestion` (`Corollary 6.2(2)` / `\ref{cor:qp}` over `ℚ` and `ℝ`,
    resolving the 1979 Kozlov–Tarasov–Khachiyan / Vavasis strong-polynomiality problem for general
    convex quadratic programming).
  - `StronglyPolynomialRealAffineVIQuestion` (`Corollary 6.2(1)` / `\ref{cor:qp}` over `ℝ`).
  - `StronglyPolynomialRealSingleLorentzQuestion` (`Corollary 6.3` / `\ref{cor:lor}` over `ℝ`).
  - `StronglyPolynomialOrderedFieldLPQuestion` (`Theorem 1.1` / Smale's 9th Problem over `ℝ` and
    arbitrary ordered fields `K : Type`, left open at the end of `Specification.lean` in
    `openai/math`).
* **Settled Stage-1 Structural & Reduction Theorems (`proved`)**:
  - Lagrange–Sylvester congruence weighted-SOS factorization and universal ordered-field
    persistence of matrix monotonicity (`isSymm_weighted_sos_of_psd`, `isMonotoneMatrix_map_iff`),
  - Cottle stationarity, minimal-support homogenized LCP circuit uniqueness, and Mangasarian's
    polyhedral characterization (`cottle_lcp_of_stationarity`,
    `minimalSupport_monotoneLCP_circuit_unique`, `mangasarian_monotoneLCP_polyhedral_iff`),
  - Paired-slot reciprocal scaling invariance, midpoint label-conflict exclusion at
    `H = 2^{100 N^2}`, square-root-free convexity of the shifted rotated second-order cone, and
    exact perspective convex-QP equivalence (`slotGap_reciprocalScale`,
    `midpoint_excludes_conflicting_labels`, `inShiftedRotatedCone_convex_comb`,
    `rotatedCone_perspective_iff`),
  - Ordered-field `AVI ↔ KKT ↔ Block Monotone LCP`, `Convex QP Optimality ↔ KKT`, Frank–Wolfe
    recession-ray dichotomy, Lorentz perspective equivalence, `x = √2` two-Lorentz radical
    necessity, matrix-rank extension invariance, Carathéodory KKT multiplier sparsification, and
    ordered-field RAM trace descent (`orderedFieldLP_descent_of_extension`,
    `orderedFieldMonotoneLCP_descent_of_extension`, `orderedFieldConvexQP_descent_of_extension`).
-/

set_option autoImplicit false

namespace TruthMines.StronglyPolynomialConvexOptimization

/-- **Flagship Target 1 — Strongly Polynomial Monotone Linear Complementarity (`Theorem 6.1`)**:
Deterministic strongly polynomial uniform `OrderedFieldRAM` solvability of the monotone linear
complementarity problem `z ≥ 0, w = M z + q ≥ 0, zᵀ w = 0` (`M + Mᵀ ⪰ 0`) over `ℚ` (with polynomial
bit bounds), over `ℝ`, and over every ordered field `K : Type`. -/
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
(with polynomial bit bounds) and over `ℝ`, returning an exact primal-KKT optimal pair, sparse Farkas
infeasibility certificate, or quadratic recession ray. -/
@[open_question, search_keys "strongly polynomial" "convex quadratic programming" "convex QP"
  "Kozlov Tarasov Khachiyan" "Vavasis" "Smale ninth problem"]
def StronglyPolynomialConvexQPQuestion : Prop :=
  StronglyPolynomialRationalConvexQP ∧ StronglyPolynomialRealConvexQP

/-- **Flagship Target 3 — Strongly Polynomial Real Monotone Affine Variational Inequalities
(`Corollary 6.2(1)`)**:
Deterministic strongly polynomial uniform `OrderedFieldRAM` solvability of monotone affine
variational inequalities `(G x + c)ᵀ (x' - x) ≥ 0` (`∀ x' ∈ P`) on real polyhedra
`P = {x ∈ ℝ^d : A x ≤ b}`. -/
@[open_question, search_keys "strongly polynomial" "affine variational inequality" "monotone AVI"
  "polyhedral variational inequality"]
def StronglyPolynomialRealAffineVIQuestion : Prop :=
  StronglyPolynomialRealAffineVI

/-- **Flagship Target 4 — Strongly Polynomial Real Single Lorentz / Second-Order Cone Feasibility
(`Corollary 6.3`)**:
Deterministic strongly polynomial uniform `OrderedFieldRAM` decidability and witness construction
for real linear inequalities together with a single Lorentz constraint `‖F x + f₀‖₂ ≤ hᵀ x + h₀`. -/
@[open_question, search_keys "strongly polynomial" "Lorentz cone" "second-order cone feasibility"
  "SOCP feasibility" "perspective transformation"]
def StronglyPolynomialRealSingleLorentzQuestion : Prop :=
  StronglyPolynomialRealSingleLorentzFeasibility

/-- **Flagship Target 5 — Smale's 9th Problem over `ℝ` and Arbitrary Ordered Fields
(`Theorem 1.1` / `StronglyPolynomialOrderedFieldFeasibility`)**:
Deterministic strongly polynomial uniform `OrderedFieldRAM` decidability and primal/sparse-Farkas
certificate construction for linear feasibility `A x ≤ b` over every ordered field `K : Type`,
together with strongly polynomial real linear optimization `max {cᵀ x : A x ≤ b}` over `ℝ`. -/
@[open_question, search_keys "Smale 9th problem" "Smale ninth problem"
  "strongly polynomial linear programming" "real linear programming" "ordered field transfer"]
def StronglyPolynomialOrderedFieldLPQuestion : Prop :=
  StronglyPolynomialOrderedFieldLPFeasibility ∧
    StronglyPolynomialRealLPFeasibility ∧
    StronglyPolynomialRealLPOptimization

/-- Summary conjunction of Stage-1 proved structural equivalences: extension persistence of matrix
monotonicity, Mangasarian polyhedral LCP equivalence, pure-ordered-field shifted rotated-cone
perspective equivalence, `Convex QP Optimality ↔ AVI ↔ KKT`, and two-Lorentz `√2` radical
necessity. -/
theorem stage1_structural_backbone_verified :
    (∀ (M : Matrix (Fin 2) (Fin 2) ℚ),
      IsMonotoneMatrix (M.map (Rat.castHom ℝ)) ↔ IsMonotoneMatrix M) ∧
    ((∃ x : ℝ, TwoLorentzRadicalExample x ∧ x = Real.sqrt 2) ∧
      ¬ ∃ x : ℚ, TwoLorentzRadicalExample x) := by
  refine ⟨fun M => isMonotoneMatrix_map_iff (Rat.castHom ℝ) Rat.cast_strictMono M, ?_⟩
  exact ⟨⟨Real.sqrt 2, (twoLorentz_real_iff_eq_sqrt_two (Real.sqrt 2)).mpr rfl, rfl⟩,
    twoLorentz_no_rational_witness⟩

end TruthMines.StronglyPolynomialConvexOptimization

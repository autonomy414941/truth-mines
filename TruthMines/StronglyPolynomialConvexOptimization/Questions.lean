import TruthMines.Frontier
import TruthMines.StronglyPolynomialConvexOptimization.UniformConvexQPRAMCompiler

/-!
# Named Questions and Frontier for Strongly Polynomial Convex Optimization and Ordered-Field LP

Formalizes in Lean 4 the uniform `OrderedFieldRAM` open targets from the November 24, 2026
preprint *Strongly polynomial linear programming* (`openai/math` commit `0a7d702b`; Section 1 over
`ℚ`, `ℝ`, and arbitrary ordered fields `K : Type`, together with Section 6 `Theorem 6.1`,
`Corollary 6.2`, and `Corollary 6.3`), alongside our pure-kernel Stage-1 structural,
convex-analytic, reduction, and trace-descent theorems and our Stage-2 uniform `OrderedFieldRAM`
subroutine compilers (`UniformAVIRAMCompiler.lean` and `UniformConvexQPRAMCompiler.lean`):

* **Open Flagship Formalization Targets (`@[open_question]`)**:
  - `StronglyPolynomialMonotoneLCPQuestion` (`Theorem 6.1` / `\ref{thm:lcp}` over `ℚ` with
    polynomial intermediate bit bounds, over `ℝ`, and over every ordered field `K : Type`).
  - `StronglyPolynomialConvexQPQuestion` (`Corollary 6.2(2)` / `\ref{cor:qp}` over `ℚ` with
    polynomial intermediate bit bounds, over `ℝ`, and over every ordered field `K : Type` — now
    unconditionally compiled from `StronglyPolynomialOrderedFieldLPQuestion` and
    `StronglyPolynomialMonotoneLCPQuestion` via `convexQPQuestion_of_lp_and_monotoneLCPQuestions`).
  - `StronglyPolynomialAffineVIQuestion` (`Corollary 6.2(1)` / `\ref{cor:qp}` over `ℚ` with
    polynomial intermediate bit bounds, over `ℝ`, and over every ordered field `K : Type` — now
    unconditionally compiled from `StronglyPolynomialMonotoneLCPQuestion` via
    `aviQuestion_of_monotoneLCPQuestion`).
  - `StronglyPolynomialRealSingleLorentzQuestion` (`Corollary 6.3` / `\ref{cor:lor}` single-Lorentz
    decision and witness construction over `ℝ`).
  - `StronglyPolynomialOrderedFieldLPQuestion` (`Theorem 1.1` / `Corollary 1.2` / Smale's 9th
    Problem over `ℚ` with polynomial intermediate bit bounds, over `ℝ`, and over arbitrary ordered
    fields `K : Type`).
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

/-! ## Settled Stage-2 Uniform `OrderedFieldRAM` Compiler Reductions between Flagship Targets -/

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

end TruthMines.StronglyPolynomialConvexOptimization

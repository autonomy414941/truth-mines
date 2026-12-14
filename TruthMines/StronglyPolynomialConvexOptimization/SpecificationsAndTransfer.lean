module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TruthMines.Core.Optimization.OrderedFieldRAM
public import TruthMines.StronglyPolynomialConvexOptimization.QuadraticReductionsAndLorentzCones
public import TruthMines.StronglyPolynomialConvexOptimization.RotatedConePerspectivePricing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Ordered-Field RAM Specifications, Certificate Soundness, and Extension-Field Descent

Provides the exact uniform `OrderedFieldRAM` input/output specifications, certificate soundness and
mutual-exclusion theorems, Carathéodory KKT multiplier sparsification, matrix-rank extension
invariance, and ordered-field trace transfer and descent theorems for:

1. **Smale's 9th Problem over `ℝ` and Arbitrary Ordered Fields `K` (`Theorem 1.1` / `\ref{thm:lp}`)**:
   `StronglyPolynomialOrderedFieldLPFeasibility`, `StronglyPolynomialRealLPFeasibility`,
   `StronglyPolynomialOrderedFieldLPOptimization`, and `StronglyPolynomialRealLPOptimization`.
2. **Strongly Polynomial Monotone Linear Complementarity (`Theorem 6.1` / `\ref{thm:lcp}`)**:
   `StronglyPolynomialRationalMonotoneLCP`, `StronglyPolynomialRealMonotoneLCP`, and
   `StronglyPolynomialOrderedFieldMonotoneLCP`.
3. **Strongly Polynomial Monotone Affine Variational Inequalities and General Convex Quadratic
   Programming (`Corollary 6.2` / `\ref{cor:qp}`)**:
   `StronglyPolynomialRealAffineVI`, `StronglyPolynomialOrderedFieldAffineVI`,
   `StronglyPolynomialRationalConvexQP`, `StronglyPolynomialRealConvexQP`, and
   `StronglyPolynomialOrderedFieldConvexQP`.
4. **Strongly Polynomial Single Lorentz / Second-Order Cone Feasibility
   (`Corollary 6.3` / `\ref{cor:lor}`)**:
   `StronglyPolynomialRealSingleLorentzFeasibility`.

Also proves **ordered-field extension descent** (`orderedFieldLP_descent_of_extension`,
`orderedFieldMonotoneLCP_descent_of_extension`, `orderedFieldAffineVI_descent_of_extension`,
`orderedFieldConvexQP_descent_of_extension`): whenever a uniform `Program` halts with a valid output
over an ordered extension field `L` (such as `ℝ` or a real closure of `K`) on the embedded input,
the exact same program halts in the identical step count over `K` itself and produces a valid
primal solution or dual certificate in `K`, together with an end-to-end verified uniform 1D solver
(`solve1DLinearProgram_correct`) demonstrating concrete RAM trace execution.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.StronglyPolynomialConvexOptimization

open Finset Matrix Module TruthMines.Core.Optimization TruthMines.Core.Optimization.OrderedFieldRAM
open scoped BigOperators Matrix

/-! ## Input Tape Encodings and Homomorphism Compatibility -/

section InputTapes

variable {K L : Type*} [Field K] [Field L]

/-- Linear feasibility input tape: `A` in row-major order followed by `b`. -/
def lpInput {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) : List K :=
  matrixEntries A ++ List.ofFn b

/-- Linear optimization input tape: `A` by rows, `b`, and objective `c`. -/
def lpOptInput {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K) :
    List K :=
  lpInput A b ++ List.ofFn c

/-- Monotone LCP input tape: `M` by rows followed by `q`. -/
def lcpInput {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) : List K :=
  matrixEntries M ++ List.ofFn q

/-- Affine variational inequality and convex QP input tape: `A` by rows, `b`, `G` by rows, `c`. -/
def qpInput {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K) : List K :=
  lpInput A b ++ matrixEntries G ++ List.ofFn c

/-- Single-Lorentz feasibility input tape: `A` by rows, `b`, `F` by rows, `f₀`, `h`, and `h₀`. -/
def singleLorentzInput {m k d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K) : List K :=
  lpInput A b ++ matrixEntries F ++ List.ofFn f₀ ++ List.ofFn h ++ [h₀]

@[simp] theorem lpInput_map (f : K →+* L) {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) :
    (lpInput A b).map f = lpInput (A.map f) (f ∘ b) := by
  simp [lpInput, matrixEntries_map, List.map_ofFn]

@[simp] theorem lpOptInput_map (f : K →+* L) {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (c : Fin d → K) :
    (lpOptInput A b c).map f = lpOptInput (A.map f) (f ∘ b) (f ∘ c) := by
  simp [lpOptInput, List.map_ofFn]

@[simp] theorem lcpInput_map (f : K →+* L) {N : Nat} (M : Matrix (Fin N) (Fin N) K)
    (q : Fin N → K) :
    (lcpInput M q).map f = lcpInput (M.map f) (f ∘ q) := by
  simp [lcpInput, List.map_ofFn]

@[simp] theorem qpInput_map (f : K →+* L) {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K) :
    (qpInput A b G c).map f = qpInput (A.map f) (f ∘ b) (G.map f) (f ∘ c) := by
  simp [qpInput, List.map_ofFn]

@[simp] theorem singleLorentzInput_map (f : K →+* L) {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (F : Matrix (Fin k) (Fin d) K)
    (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K) :
    (singleLorentzInput A b F f₀ h h₀).map f =
      singleLorentzInput (A.map f) (f ∘ b) (F.map f) (f ∘ f₀) (f ∘ h) (f h₀) := by
  simp [singleLorentzInput, List.map_ofFn]

theorem totalBits_append (xs ys : List ℚ) :
    totalBits (xs ++ ys) = totalBits xs + totalBits ys := by
  simp [totalBits, List.map_append, List.sum_append]

theorem ratBits_ge_three (q : ℚ) : 3 ≤ ratBits q := by
  unfold ratBits
  omega

end InputTapes

/-! ## Matrix Rank Invariance Under Ordered-Field Embeddings -/

section RankInvariance

private theorem isUnit_matrix_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {m : Nat} {V : Matrix (Fin m) (Fin m) K} (hV : IsUnit V) :
    IsUnit (V.map f) := by
  rcases hV with ⟨u, rfl⟩
  refine ⟨⟨u.val.map f, u.inv.map f, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.map_mul, u.val_inv]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · rw [← Matrix.map_mul, u.inv_val]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem rank_mul_isUnit_left {L : Type*} [Field L] {m : Nat}
    {V M : Matrix (Fin m) (Fin m) L} (hV : IsUnit V) :
    (V * M).rank = M.rank := by
  rcases hV with ⟨u, rfl⟩
  apply le_antisymm (Matrix.rank_mul_le_right u.val M)
  calc
    M.rank = (u.inv * (u.val * M)).rank := by rw [← Matrix.mul_assoc, u.inv_val, Matrix.one_mul]
    _ ≤ (u.val * M).rank := Matrix.rank_mul_le_right u.inv (u.val * M)

private theorem rank_mul_isUnit_right {L : Type*} [Field L] {m : Nat}
    {M U : Matrix (Fin m) (Fin m) L} (hU : IsUnit U) :
    (M * U).rank = M.rank := by
  rcases hU with ⟨u, rfl⟩
  apply le_antisymm (Matrix.rank_mul_le_left M u.val)
  calc
    M.rank = ((M * u.val) * u.inv).rank := by rw [Matrix.mul_assoc, u.val_inv, Matrix.mul_one]
    _ ≤ (M * u.val).rank := Matrix.rank_mul_le_left (M * u.val) u.inv

/-- Matrix rank over ordered fields is invariant under every field embedding `f : K →+* L`. -/
theorem matrix_rank_map {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Field L] [LinearOrder L] [IsStrictOrderedRing L] (f : K →+* L)
    {m d : Nat} (A : Matrix (Fin m) (Fin d) K) :
    (A.map f).rank = A.rank := by
  classical
  let M : Matrix (Fin m) (Fin m) K := A * A.transpose
  have hMrank : M.rank = A.rank := Matrix.rank_self_mul_transpose A
  obtain ⟨V, U, e, hV, hU, hnorm⟩ := Matrix.exists_rank_normal_form M
  have hMmap : M.map f = (A.map f) * (A.map f).transpose := by
    dsimp [M]
    rw [Matrix.map_mul]
    rfl
  have hL_rank : (M.map f).rank = (A.map f).rank := by
    rw [hMmap, Matrix.rank_self_mul_transpose]
  rw [← hMrank, ← hL_rank]
  have hVmap := isUnit_matrix_map f hV
  have hUmap := isUnit_matrix_map f hU
  have h1 : (V.map f * M.map f * U.map f).rank = (M.map f).rank := by
    rw [rank_mul_isUnit_right hUmap, rank_mul_isUnit_left hVmap]
  rw [← h1, ← Matrix.map_mul, ← Matrix.map_mul, hnorm]
  let w : Fin M.rank ⊕ Fin (Fintype.card (Fin m) - M.rank) → L :=
    Sum.elim (fun _ => (1 : L)) (fun _ => (0 : L))
  have hdiag :
      (((Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) K) 0 0 0).submatrix e e).map f) =
        (Matrix.diagonal w).submatrix e e := by
    ext i j
    cases h_ei : e i with
    | inl a =>
      cases h_ej : e j with
      | inl b =>
        have heq : (a = b) ↔ (e i = e j) := by rw [h_ei, h_ej]; simp
        by_cases hab : a = b
        · subst hab
          simp [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, h_ei, h_ej, w]
        · have hne : e i ≠ e j := by
            intro he
            apply hab
            have : (Sum.inl a : Fin M.rank ⊕ Fin (Fintype.card (Fin m) - M.rank)) = Sum.inl b :=
              h_ei.symm.trans (he.trans h_ej)
            exact Sum.inl.inj this
          simp [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, h_ei, h_ej, hab, w]
      | inr b =>
        simp [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, h_ei, h_ej, w]
    | inr a =>
      cases h_ej : e j with
      | inl b =>
        simp [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, h_ei, h_ej, w]
      | inr b =>
        simp [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply,
          h_ei, h_ej, w]
  rw [hdiag, Matrix.rank_submatrix, Matrix.rank_diagonal]
  let equiv : {s : Fin M.rank ⊕ Fin (Fintype.card (Fin m) - M.rank) // w s ≠ 0} ≃ Fin M.rank :=
    { toFun := fun ⟨s, hs⟩ =>
        match s with
        | .inl a => a
        | .inr b => False.elim (hs (by simp [w]))
      invFun := fun a => ⟨.inl a, by simp [w]⟩
      left_inv := fun ⟨s, hs⟩ => by
        cases s with
        | inl a => rfl
        | inr b => exact False.elim (hs (by simp [w]))
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr equiv).trans (Fintype.card_fin M.rank)

end RankInvariance

/-! ## Output Predicates, Certificate Soundness, and Carathéodory Sparsification -/

section Specifications

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Linear inequality feasibility `A x ≤ b`. -/
def LPFeasible {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (x : Fin d → K) : Prop :=
  A *ᵥ x ≤ b

/-- Sparse Farkas infeasibility certificate `y ≥ 0`, `Aᵀ y = 0`, `bᵀ y < 0`, `|supp(y)| ≤ rank A + 1`
matching `Specification.lean` of `Strongly-polynomial-linear-programming`. -/
def LPCertificate {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b y : Fin m → K) : Prop :=
  0 ≤ y ∧ A.transpose *ᵥ y = 0 ∧ b ⬝ᵥ y < 0 ∧
    (Finset.univ.filter fun i => y i ≠ 0).card ≤ A.rank + 1

/-- Linear feasibility output: tag `0` primal solution, tag `1` sparse Farkas certificate. -/
def LPFeasibilityOutput {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (s : State K) : Prop :=
  (s.output = some 0 ∧ LPFeasible A b (readVector s 0 d)) ∨
    (s.output = some 1 ∧ LPCertificate A b (readVector s 0 m))

/-- Normalized ordered-field linear feasibility output (`bᵀ y = -1` on tag `1`). -/
def NormalizedLPFeasibilityOutput {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (s : State K) : Prop :=
  (s.output = some 0 ∧ LPFeasible A b (readVector s 0 d)) ∨
    (s.output = some 1 ∧ LPCertificate A b (readVector s 0 m) ∧ b ⬝ᵥ readVector s 0 m = -1)

/-- Linear optimization output (`max {cᵀ x : A x ≤ b}`) over an ordered field `K`:
tag `0` sparse infeasibility certificate, tag `1` primal-dual optimal pair with zero duality gap,
tag `2` feasible base point and normalized recession ray `A v ≤ 0`, `cᵀ v = 1`. -/
def LPOptimizationOutput {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (c : Fin d → K) (s : State K) : Prop :=
  let x := readVector s 0 d
  let y := readVector s d m
  let value := s.data (d + m)
  let v := readVector s d d
  (s.output = some 0 ∧ LPCertificate A b (readVector s 0 m)) ∨
    (s.output = some 1 ∧ LPFeasible A b x ∧ 0 ≤ y ∧ A.transpose *ᵥ y = c ∧
      c ⬝ᵥ x = value ∧ b ⬝ᵥ y = value) ∨
    (s.output = some 2 ∧ LPFeasible A b x ∧ A *ᵥ v ≤ 0 ∧ c ⬝ᵥ v = 1)

/-- Monotone LCP output (`Theorem 6.1` / `\ref{thm:lcp}`):
tag `0` returns an LCP solution `z`, tag `1` returns a dual certificate `u ≥ 0`, `Mᵀ u ≤ 0`, `qᵀ u < 0`. -/
def MonotoneLCPOutput {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K)
    (s : State K) : Prop :=
  (s.output = some 0 ∧ MonotoneLCPSolution M q (readVector s 0 N)) ∨
    (s.output = some 1 ∧ MonotoneLCPCertificate M q (readVector s 0 N))

/-- Normalized ordered-field Monotone LCP output (`qᵀ u = -1` on tag `1`). -/
def NormalizedMonotoneLCPOutput {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K)
    (s : State K) : Prop :=
  (s.output = some 0 ∧ MonotoneLCPSolution M q (readVector s 0 N)) ∨
    (s.output = some 1 ∧ MonotoneLCPCertificate M q (readVector s 0 N) ∧
      q ⬝ᵥ readVector s 0 N = -1)

/-- Monotone Affine Variational Inequality output (`Corollary 6.2(1)` / `\ref{cor:qp}`):
tag `0` returns an explicit primal-KKT pair `(x, μ)`, tag `1` returns an LCP infeasibility
certificate on `(aviBlockMatrix A G, aviBlockVec c b)`. -/
def AffineVIOutput {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K) (s : State K) : Prop :=
  (s.output = some 0 ∧ IsAVIKKTPair A b G c (readVector s 0 d) (readVector s d m)) ∨
    (s.output = some 1 ∧
      MonotoneLCPCertificate (aviBlockMatrix A G) (aviBlockVec c b)
        (readVector s 0 (d + (d + m))))

/-- General Convex Quadratic Programming output (`Corollary 6.2(2)` / `\ref{cor:qp}`):
tag `0` returns a sparse Farkas infeasibility certificate for `P = {x | A x ≤ b}`,
tag `1` returns a primal optimizer `x` and KKT multiplier `μ`,
tag `2` returns a feasible base point `x₀` and quadratic recession ray `dir` (`A dir ≤ 0`,
`G dir = 0`, `cᵀ dir < 0`). -/
def ConvexQPOutput {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K) (s : State K) : Prop :=
  let x := readVector s 0 d
  let μ := readVector s d m
  let dir := readVector s d d
  (s.output = some 0 ∧ LPCertificate A b (readVector s 0 m)) ∨
    (s.output = some 1 ∧ IsAVIKKTPair A b G c x μ) ∨
    (s.output = some 2 ∧ LPFeasible A b x ∧ IsQPRecessionRay A G c dir)

/-- Single-Lorentz feasibility decision output (`Corollary 6.3` / `\ref{cor:lor}`):
tag `0` returns a primal feasible point `x`, tag `1` reports infeasibility. -/
def SingleLorentzDecisionOutput {m k d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    (s : State K) : Prop :=
  (s.output = some 0 ∧ SingleLorentzFeasible A b F f₀ h h₀ (readVector s 0 d)) ∨
    (s.output = some 1 ∧ ¬ ∃ x : Fin d → K, SingleLorentzFeasible A b F f₀ h h₀ x)

/-! ### Certificate Soundness, Exclusivity, and Carathéodory Sparsification -/

/-- Every `LPCertificate` excludes primal feasibility (`Farkas.certificate_excludes_feasible`). -/
theorem lpCertificate_excludes_feasible {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    {y : Fin m → K} (hy : LPCertificate A b y) : ¬ ∃ x : Fin d → K, LPFeasible A b x :=
  Farkas.certificate_excludes_feasible A b hy.1 hy.2.1 hy.2.2.1

/-- Over every ordered field `K`, every linear system `A x ≤ b` admits either a primal solution or
a normalized sparse `LPCertificate` (`bᵀ y = -1`). -/
theorem exists_normalizedLPFeasibility_witness {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) :
    (∃ x : Fin d → K, LPFeasible A b x) ∨
      (∃ y : Fin m → K, LPCertificate A b y ∧ b ⬝ᵥ y = -1) := by
  rcases Farkas.sparse_alternative A b with hx | ⟨y, hy0, hAy, hby, hcard⟩
  · exact Or.inl hx
  · exact Or.inr ⟨y, ⟨hy0, hAy, by linarith, hcard⟩, hby⟩

/-- Support-preserving normalization of any Farkas multiplier via `Farkas.sparse_certificate_supported`
and `Farkas.sparse_certificate`. -/
theorem lpCertificate_normalize_supported {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b y : Fin m → K) (hy0 : 0 ≤ y) (hAy : A.transpose *ᵥ y = 0) (hby : b ⬝ᵥ y < 0) :
    (∃ z : Fin m → K, LPCertificate A b z ∧ b ⬝ᵥ z = -1 ∧
      Function.support z ⊆ Function.support y) ∧
    (∃ z : Fin m → K, LPCertificate A b z ∧ b ⬝ᵥ z = -1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz0, hAz, hbz, hcard, hsupp⟩ :=
      Farkas.sparse_certificate_supported A b y hy0 hAy hby
    exact ⟨z, ⟨hz0, hAz, by linarith, hcard⟩, hbz, hsupp⟩
  · obtain ⟨z, hz0, hAz, hbz, hcard⟩ := Farkas.sparse_certificate A b y hy0 hAy hby
    exact ⟨z, ⟨hz0, hAz, by linarith, hcard⟩, hbz⟩

/-- Marked-coordinate homogeneous slack subspace primal-dual dichotomy (`lp.tex` §2.1 & §2.3),
unifying `Farkas.subspace_coordinate_alternative`, `Farkas.slackMap`, `Farkas.slack_primal_iff`,
`Farkas.slack_orthogonal_iff`, and `Farkas.slack_dual_iff`. -/
theorem lp_homogeneous_slack_dichotomy {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) :
    (let W := LinearMap.range (Farkas.slackMap A b)
     ((∃ w ∈ W, 0 ≤ w ∧ 0 < w 0) ↔ ∃ x : Fin d → K, LPFeasible A b x) ∧
     ((∃ w ∈ W.orthogonalBilin (dotProductBilin K K), 0 ≤ w ∧ 0 < w 0) ↔
       ∃ y : Fin m → K, LPCertificate A b y) ∧
     ((∃ w ∈ W, 0 ≤ w ∧ 0 < w 0) ↔
       ¬ ∃ w ∈ W.orthogonalBilin (dotProductBilin K K), 0 ≤ w ∧ 0 < w 0)) ∧
    ∀ (y : Fin m → K),
      (Fin.cons (1 : K) y : Fin (m + 1) → K) ∈
        (LinearMap.range (Farkas.slackMap A b)).orthogonalBilin (dotProductBilin K K) ↔
        A.transpose *ᵥ y = 0 ∧ b ⬝ᵥ y = -1 := by
  refine ⟨⟨Farkas.slack_primal_iff A b, ?_,
    Farkas.subspace_coordinate_alternative (LinearMap.range (Farkas.slackMap A b)) 0⟩,
    fun y => by simpa using Farkas.slack_orthogonal_iff A b 1 y⟩
  rw [Farkas.slack_dual_iff]
  constructor
  · rintro ⟨y, hy0, hAy, hby⟩
    obtain ⟨z, hz, _⟩ := (lpCertificate_normalize_supported A b y hy0 hAy hby).2
    exact ⟨z, hz⟩
  · rintro ⟨y, hy0, hAy, hby, _⟩
    exact ⟨y, hy0, hAy, hby⟩

/-- **Carathéodory Sparsification of KKT Multipliers (`Farkas.independent_nonneg_sum_supported`,
`Farkas.sparse_nonneg_sum_supported`)**:
Every KKT multiplier `μ` in `IsAVIKKTPair A b G c x μ` can be replaced by a KKT multiplier `μ'`
supported on a subset of `supp(μ)` whose active constraint gradients `{A_{i, •} | μ'_i ≠ 0}` are
linearly independent (in particular, with at most `d` active multipliers). -/
theorem caratheodory_kkt_multiplier_sparsification {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K} {G : Matrix (Fin d) (Fin d) K}
    {c x : Fin d → K} {μ : Fin m → K} (hkkt : IsAVIKKTPair A b G c x μ) :
    (∃ μ' : Fin m → K, IsAVIKKTPair A b G c x μ' ∧
      LinearIndepOn K A.row (Function.support μ') ∧ Function.support μ' ⊆ Function.support μ) ∧
    (∃ μ' : Fin m → K, IsAVIKKTPair A b G c x μ' ∧
      (Finset.univ.filter fun i => μ' i ≠ 0).card ≤ d) := by
  classical
  rcases hkkt with ⟨hx, hμ0, hstat, hcomp⟩
  have hsum_eq (z : Fin m → K) : (∑ i : Fin m, z i • A.row i) = A.transpose *ᵥ z := by
    funext j
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.row_apply, mul_comm]
  have hcomp_of_sub {z : Fin m → K} (hsub : Function.support z ⊆ Function.support μ) :
      z ⬝ᵥ (b - A *ᵥ x) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hzi : z i = 0
    · simp [hzi]
    · have hμi : μ i ≠ 0 := hsub hzi
      have hle : μ i * (b - A *ᵥ x) i ≤ ∑ j : Fin m, μ j * (b - A *ᵥ x) j :=
        Finset.single_le_sum
          (fun j _ => mul_nonneg (hμ0 j) (sub_nonneg.mpr (hx j)))
          (Finset.mem_univ i)
      have hterm0 : μ i * (b - A *ᵥ x) i = 0 :=
        le_antisymm (hle.trans_eq hcomp) (mul_nonneg (hμ0 i) (sub_nonneg.mpr (hx i)))
      rcases mul_eq_zero.mp hterm0 with h0 | hslack
      · exact False.elim (hμi h0)
      · simp [hslack]
  refine ⟨?_, ?_⟩
  · obtain ⟨μ', hμ'0, hrep, hind, hsub⟩ :=
      Farkas.independent_nonneg_sum_supported A.row μ hμ0
    rw [hsum_eq, hsum_eq] at hrep
    exact ⟨μ', ⟨hx, hμ'0, by rwa [hrep], hcomp_of_sub hsub⟩, hind, hsub⟩
  · obtain ⟨μ', hμ'0, hrep, hcard, hsub⟩ :=
      Farkas.sparse_nonneg_sum_supported A.row μ hμ0
    rw [hsum_eq, hsum_eq] at hrep
    have hcard_d : (Finset.univ.filter fun i => μ' i ≠ 0).card ≤ d := by
      simpa [Module.finrank_fintype_fun_eq_card] using hcard
    exact ⟨μ', ⟨hx, hμ'0, by rwa [hrep], hcomp_of_sub hsub⟩, hcard_d⟩

/-- Tag `1` of `LPOptimizationOutput` implies universal primal optimality over `P` by weak duality. -/
theorem lpOptimizationOutput_tag1_optimal {m d : Nat} {A : Matrix (Fin m) (Fin d) K}
    {b : Fin m → K} {c _x : Fin d → K} {y : Fin m → K} {value : K}
    (hAy : A.transpose *ᵥ y = c) (hy0 : 0 ≤ y) (hby : b ⬝ᵥ y = value)
    {z : Fin d → K} (hz : LPFeasible A b z) :
    c ⬝ᵥ z ≤ value := by
  rw [← hby, ← hAy]
  have htr : (A.transpose *ᵥ y) ⬝ᵥ z = (A *ᵥ z) ⬝ᵥ y := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [htr]
  have : 0 ≤ (b - A *ᵥ z) ⬝ᵥ y :=
    dotProduct_nonneg_of_nonneg (fun i => sub_nonneg.mpr (hz i)) hy0
  rw [sub_dotProduct] at this
  linarith

/-- Tag `0` of `AffineVIOutput` produces a genuine AVI solution, while tag `1` strictly excludes
any AVI solution. -/
theorem affineVIOutput_soundness {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K) (s : State K) :
    (IsAVIKKTPair A b G c (readVector s 0 d) (readVector s d m) →
      IsAffineVISolution A b G c (readVector s 0 d)) ∧
    (MonotoneLCPCertificate (aviBlockMatrix A G) (aviBlockVec c b)
        (readVector s 0 (d + (d + m))) →
      ¬ ∃ x : Fin d → K, IsAffineVISolution A b G c x) := by
  refine ⟨fun hkkt => (avi_iff_exists_kkt A b G c _).mpr ⟨_, hkkt⟩, fun hcert hex => ?_⟩
  have hblock := (exists_avi_iff_exists_blockMonotoneLCP A b G c).mp hex
  exact monotoneLCP_certificate_excludes_solution _ _ hcert hblock

/-- Pairwise mutual exclusion and global-optimality soundness of the three `ConvexQPOutput` tags
for symmetric positive semidefinite `G`. -/
theorem convexQPOutput_soundness {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    {G : Matrix (Fin d) (Fin d) K} (hSymm : G.IsSymm) (hPSD : IsMonotoneMatrix G)
    (c : Fin d → K) :
    (∀ x μ, IsAVIKKTPair A b G c x μ →
      LPFeasible A b x ∧ ∀ x', LPFeasible A b x' → qpObjective G c x ≤ qpObjective G c x') ∧
    (∀ y, LPCertificate A b y → ¬ ∃ x μ, IsAVIKKTPair A b G c x μ) ∧
    (∀ y, LPCertificate A b y → ¬ ∃ x₀ dir, LPFeasible A b x₀ ∧ IsQPRecessionRay A G c dir) ∧
    (∀ x μ x₀ dir, IsAVIKKTPair A b G c x μ →
      ¬ (LPFeasible A b x₀ ∧ IsQPRecessionRay A G c dir)) := by
  refine ⟨fun x μ hkkt => (convexQP_optimal_iff_exists_kkt A b hSymm hPSD c x).mpr ⟨μ, hkkt⟩,
    fun y hy ⟨x, _, hkkt⟩ => lpCertificate_excludes_feasible A b hy ⟨x, hkkt.1⟩,
    fun y hy ⟨x₀, _, hx₀, _⟩ => lpCertificate_excludes_feasible A b hy ⟨x₀, hx₀⟩,
    fun x μ x₀ dir hkkt ⟨hx₀, hray⟩ => ?_⟩
  have hopt := ((convexQP_optimal_iff_exists_kkt A b hSymm hPSD c x).mpr ⟨μ, hkkt⟩).2
  obtain ⟨x', hx', hlt⟩ := qpObjective_unbounded_of_recessionRay hSymm hx₀ hray (qpObjective G c x)
  exact (not_lt_of_ge (hopt x' hx')) hlt

end Specifications

/-! ## Ordered-Field Output Equivalence and Trace Descent -/

section FieldDescent

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

omit [IsStrictOrderedRing K] [IsStrictOrderedRing L] in
private theorem vec_le_map_iff {n : Nat} (f : K →+* L) (hf : StrictMono f)
    (u v : Fin n → K) : (f ∘ u) ≤ (f ∘ v) ↔ u ≤ v :=
  ⟨fun h i => hf.le_iff_le.mp (h i), fun h i => hf.le_iff_le.mpr (h i)⟩

omit [IsStrictOrderedRing K] [IsStrictOrderedRing L] in
private theorem vec_nonneg_map_iff {n : Nat} (f : K →+* L) (hf : StrictMono f)
    (u : Fin n → K) : (0 : Fin n → L) ≤ (f ∘ u) ↔ 0 ≤ u := by
  have h0 : (0 : Fin n → L) = f ∘ (0 : Fin n → K) := by funext _; exact (map_zero f).symm
  rw [h0]
  exact vec_le_map_iff f hf 0 u

omit [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L] in
private theorem vec_eq_zero_map_iff {n : Nat} (f : K →+* L) (u : Fin n → K) :
    (f ∘ u) = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    exact (map_eq_zero f).mp (congrFun h i)
  · rintro rfl
    funext _
    exact map_zero f

private theorem mulVec_comp_map {m d : Nat} (f : K →+* L) (A : Matrix (Fin m) (Fin d) K)
    (x : Fin d → K) : (A.map f) *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) := by
  funext i
  simp [Matrix.mulVec, dotProduct, Function.comp_apply, map_sum, map_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L] in
private theorem transpose_map_eq {m d : Nat} (f : K →+* L) (A : Matrix (Fin m) (Fin d) K) :
    (A.map f).transpose = A.transpose.map f := by
  ext i j
  simp [Matrix.transpose_apply]

private theorem dotProduct_comp_map {n : Nat} (f : K →+* L) (u v : Fin n → K) :
    (f ∘ u) ⬝ᵥ (f ∘ v) = f (u ⬝ᵥ v) := by
  simp [dotProduct, Function.comp_apply, map_sum, map_mul]

theorem lpCertificate_map_iff (f : K →+* L) (hf : StrictMono f)
    {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b y : Fin m → K) :
    LPCertificate (A.map f) (f ∘ b) (f ∘ y) ↔ LPCertificate A b y := by
  unfold LPCertificate
  have hsupp : (Finset.univ.filter fun i : Fin m => (f ∘ y) i ≠ 0) =
      (Finset.univ.filter fun i : Fin m => y i ≠ 0) := by
    ext i
    simp [Function.comp_apply, map_eq_zero f]
  rw [hsupp, matrix_rank_map f A, vec_nonneg_map_iff f hf, transpose_map_eq,
    mulVec_comp_map, vec_eq_zero_map_iff f, dotProduct_comp_map, ← map_zero f, hf.lt_iff_lt]

theorem normalizedLPFeasibilityOutput_map_iff (f : K →+* L) (hf : StrictMono f)
    {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (s : State K) :
    NormalizedLPFeasibilityOutput (A.map f) (f ∘ b) (mapState f s) ↔
      NormalizedLPFeasibilityOutput A b s := by
  unfold NormalizedLPFeasibilityOutput LPFeasible
  have ho : (mapState f s).output = s.output := rfl
  have hm1 : f (-1 : K) = (-1 : L) := by simp
  rw [ho, mapState_readVector, mapState_readVector, mulVec_comp_map, vec_le_map_iff f hf,
    lpCertificate_map_iff f hf, dotProduct_comp_map, ← hm1, f.injective.eq_iff]

theorem monotoneLCPOutput_map_iff (f : K →+* L) (hf : StrictMono f)
    {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) (s : State K) :
    MonotoneLCPOutput (M.map f) (f ∘ q) (mapState f s) ↔ MonotoneLCPOutput M q s := by
  unfold MonotoneLCPOutput MonotoneLCPSolution MonotoneLCPCertificate
  have ho : (mapState f s).output = s.output := rfl
  let z := readVector s 0 N
  have hw : (M.map f) *ᵥ (f ∘ z) + (f ∘ q) = f ∘ (M *ᵥ z + q) := by
    rw [mulVec_comp_map]
    funext i
    simp [Function.comp_apply]
  have hMu : (M.map f).transpose *ᵥ (f ∘ z) ≤ 0 ↔ M.transpose *ᵥ z ≤ 0 := by
    rw [transpose_map_eq, mulVec_comp_map]
    have h0 : (0 : Fin N → L) = f ∘ (0 : Fin N → K) := by funext _; exact (map_zero f).symm
    rw [h0]
    exact vec_le_map_iff f hf _ _
  rw [ho, mapState_readVector]
  change ((s.output = some 0 ∧ (0 ≤ f ∘ z ∧ 0 ≤ (M.map f) *ᵥ (f ∘ z) + (f ∘ q) ∧
      (f ∘ z) ⬝ᵥ ((M.map f) *ᵥ (f ∘ z) + (f ∘ q)) = 0)) ∨
    (s.output = some 1 ∧ (0 ≤ f ∘ z ∧ (M.map f).transpose *ᵥ (f ∘ z) ≤ 0 ∧
      (f ∘ q) ⬝ᵥ (f ∘ z) < 0))) ↔ _
  rw [hw, vec_nonneg_map_iff f hf z, vec_nonneg_map_iff f hf (M *ᵥ z + q),
    dotProduct_comp_map, map_eq_zero f, hMu, dotProduct_comp_map, ← map_zero f, hf.lt_iff_lt]

theorem isAVIKKTPair_map_iff (f : K →+* L) (hf : StrictMono f)
    {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c x : Fin d → K) (μ : Fin m → K) :
    IsAVIKKTPair (A.map f) (f ∘ b) (G.map f) (f ∘ c) (f ∘ x) (f ∘ μ) ↔
      IsAVIKKTPair A b G c x μ := by
  unfold IsAVIKKTPair
  have hstat :
      (G.map f) *ᵥ (f ∘ x) + (f ∘ c) + (A.map f).transpose *ᵥ (f ∘ μ) =
        f ∘ (G *ᵥ x + c + A.transpose *ᵥ μ) := by
    rw [transpose_map_eq, mulVec_comp_map, mulVec_comp_map]
    funext j
    simp [Function.comp_apply]
  have hslack : (f ∘ b) - (A.map f) *ᵥ (f ∘ x) = f ∘ (b - A *ᵥ x) := by
    rw [mulVec_comp_map]
    funext i
    simp [Function.comp_apply]
  rw [hstat, hslack, mulVec_comp_map, vec_le_map_iff f hf, vec_nonneg_map_iff f hf,
    vec_eq_zero_map_iff f, dotProduct_comp_map, map_eq_zero f]

theorem affineVIOutput_map_iff (f : K →+* L) (hf : StrictMono f)
    {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K) (s : State K) :
    AffineVIOutput (A.map f) (f ∘ b) (G.map f) (f ∘ c) (mapState f s) ↔
      AffineVIOutput A b G c s := by
  unfold AffineVIOutput
  have ho : (mapState f s).output = s.output := rfl
  have hblockM : aviBlockMatrix (A.map f) (G.map f) = (aviBlockMatrix A G).map f := by
    ext r col
    unfold aviBlockMatrix
    refine Fin.addCases (fun i => ?_) (fun r' => Fin.addCases (fun i => ?_) (fun k => ?_) r') r <;>
      refine Fin.addCases (fun j => ?_) (fun c' => Fin.addCases (fun j => ?_) (fun l => ?_) c') col <;>
      simp
  have hblockV : aviBlockVec (f ∘ c) (f ∘ b) = f ∘ aviBlockVec c b := by
    funext r
    unfold aviBlockVec packAVI
    refine Fin.addCases (fun i => ?_) (fun r' => Fin.addCases (fun i => ?_) (fun k => ?_) r') r <;>
      simp [Function.comp_apply]
  let u := readVector s 0 (d + (d + m))
  have hcert :
      MonotoneLCPCertificate ((aviBlockMatrix A G).map f) (f ∘ aviBlockVec c b) (f ∘ u) ↔
        MonotoneLCPCertificate (aviBlockMatrix A G) (aviBlockVec c b) u := by
    unfold MonotoneLCPCertificate
    have hMu :
        ((aviBlockMatrix A G).map f).transpose *ᵥ (f ∘ u) ≤ 0 ↔
          (aviBlockMatrix A G).transpose *ᵥ u ≤ 0 := by
      rw [transpose_map_eq, mulVec_comp_map]
      have h0 : (0 : Fin (d + (d + m)) → L) = f ∘ (0 : Fin (d + (d + m)) → K) := by
        funext _; exact (map_zero f).symm
      rw [h0]
      exact vec_le_map_iff f hf _ _
    rw [vec_nonneg_map_iff f hf, hMu, dotProduct_comp_map, ← map_zero f, hf.lt_iff_lt]
  rw [ho, mapState_readVector, mapState_readVector, mapState_readVector,
    isAVIKKTPair_map_iff f hf, hblockM, hblockV, hcert]

theorem convexQPOutput_map_iff (f : K →+* L) (hf : StrictMono f)
    {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K) (s : State K) :
    ConvexQPOutput (A.map f) (f ∘ b) (G.map f) (f ∘ c) (mapState f s) ↔
      ConvexQPOutput A b G c s := by
  unfold ConvexQPOutput LPFeasible IsQPRecessionRay
  have ho : (mapState f s).output = s.output := rfl
  let dir := readVector s d d
  have hAd : (A.map f) *ᵥ (f ∘ dir) ≤ 0 ↔ A *ᵥ dir ≤ 0 := by
    rw [mulVec_comp_map]
    have h0 : (0 : Fin m → L) = f ∘ (0 : Fin m → K) := by funext _; exact (map_zero f).symm
    rw [h0]
    exact vec_le_map_iff f hf _ _
  dsimp only
  simp only [ho, mapState_readVector]
  rw [lpCertificate_map_iff f hf, isAVIKKTPair_map_iff f hf,
    mulVec_comp_map (f := f) (A := A) (x := readVector s 0 d), vec_le_map_iff f hf,
    hAd, mulVec_comp_map (f := f) (A := G) (x := dir), vec_eq_zero_map_iff f,
    dotProduct_comp_map, ← map_zero f, hf.lt_iff_lt]

/-- Forward trace and deterministic `runExactly` transfer across strictly monotone embeddings. -/
theorem orderedFieldTrace_forward_transfer (f : K →+* L) (hf : StrictMono f)
    {p : Program} {s z : State K} {k : Nat} :
    (runExactly p s k = some z ↔
      ∃ t : Fin (k + 1) → State K, Trace p s k t ∧ t (Fin.last k) = z) ∧
    (runExactly p s k = some z →
      runExactly p (mapState f s) k = some (mapState f z) ∧
      ∃ u : Fin (k + 1) → State L,
        Trace p (mapState f s) k u ∧ u (Fin.last k) = mapState f z) := by
  refine ⟨runExactly_iff_trace k, fun hrun => ?_⟩
  have hmap : runExactly p (mapState f s) k = some (mapState f z) := by
    rw [runExactly_map f hf, hrun]
    rfl
  obtain ⟨t, ht, hlast⟩ := (runExactly_iff_trace k).mp hrun
  have hchk := runExactly_of_trace ht (Fin.last k)
  rw [hlast] at hchk
  exact ⟨hmap, mapState f ∘ t, map_trace f hf ht, by simp [hlast]⟩

/-- **Ordered-Field LP Feasibility Descent (`lp.tex` §2.4)**:
If a uniform `Program` solves the embedded LP instance `(A.map f, f ∘ b)` over an ordered extension
field `L` in `k` steps, the exact same program halts in `k` steps over `K` with a valid
`NormalizedLPFeasibilityOutput A b`. -/
theorem orderedFieldLP_descent_of_extension (f : K →+* L) (hf : StrictMono f)
    (p : Program) {m d k : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    {u : Fin (k + 1) → State L}
    (htrace : Trace p (start [m, d] (lpInput (A.map f) (f ∘ b))) k u)
    (hout : NormalizedLPFeasibilityOutput (A.map f) (f ∘ b) (u (Fin.last k))) :
    ∃ t : Fin (k + 1) → State K,
      Trace p (start [m, d] (lpInput A b)) k t ∧
      NormalizedLPFeasibilityOutput A b (t (Fin.last k)) := by
  have hstart : start [m, d] (lpInput (A.map f) (f ∘ b)) =
      mapState f (start [m, d] (lpInput A b)) := by
    rw [mapState_start, lpInput_map]
  rw [hstart] at htrace
  obtain ⟨t, ht, hmap⟩ := descends_trace f hf p (start [m, d] (lpInput A b)) htrace
  rw [← hmap (Fin.last k), normalizedLPFeasibilityOutput_map_iff f hf] at hout
  exact ⟨t, ht, hout⟩

/-- **Ordered-Field Monotone LCP Descent (`quadratic.tex` §6.3, preserving step bound `k ≤ B`)**:
Matrix monotonicity of `M` over `K` automatically persists to `M.map f` over `L`, and any `k`-step
execution (`k ≤ B`) of a uniform LCP solver over `L` descends to an identical-length `k`-step
execution (`k ≤ B`) over `K` producing a valid `MonotoneLCPOutput M q` in `K`. -/
theorem orderedFieldMonotoneLCP_descent_of_extension (f : K →+* L) (hf : StrictMono f)
    (p : Program) {N B : Nat} {M : Matrix (Fin N) (Fin N) K} (hM : IsMonotoneMatrix M)
    (q : Fin N → K)
    (hL : IsMonotoneMatrix (M.map f) →
      ∃ (k : Nat) (u : Fin (k + 1) → State L),
        Trace p (start [N] (lcpInput (M.map f) (f ∘ q))) k u ∧ k ≤ B ∧
        MonotoneLCPOutput (M.map f) (f ∘ q) (u (Fin.last k))) :
    ∃ (k : Nat) (t : Fin (k + 1) → State K),
      Trace p (start [N] (lcpInput M q)) k t ∧ k ≤ B ∧
      MonotoneLCPOutput M q (t (Fin.last k)) := by
  obtain ⟨k, u, htrace, hkB, hout⟩ := hL ((isMonotoneMatrix_map_iff f hf M).mpr hM)
  have hstart : start [N] (lcpInput (M.map f) (f ∘ q)) =
      mapState f (start [N] (lcpInput M q)) := by
    rw [mapState_start, lcpInput_map]
  rw [hstart] at htrace
  obtain ⟨t, ht, hmap⟩ := descends_trace f hf p (start [N] (lcpInput M q)) htrace
  rw [← hmap (Fin.last k), monotoneLCPOutput_map_iff f hf] at hout
  exact ⟨k, t, ht, hkB, hout⟩

/-- **Ordered-Field Affine VI Descent (`quadratic.tex` §6.3, preserving step bound `k ≤ B`)**:
Monotonicity of `G` persists to `G.map f`, and any `k`-step execution (`k ≤ B`) of a uniform AVI
solver over `L` descends with identical step count `k ≤ B` to `K`. -/
theorem orderedFieldAffineVI_descent_of_extension (f : K →+* L) (hf : StrictMono f)
    (p : Program) {m d B : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    {G : Matrix (Fin d) (Fin d) K} (hG : IsMonotoneMatrix G) (c : Fin d → K)
    (hL : IsMonotoneMatrix (G.map f) →
      ∃ (k : Nat) (u : Fin (k + 1) → State L),
        Trace p (start [m, d] (qpInput (A.map f) (f ∘ b) (G.map f) (f ∘ c))) k u ∧ k ≤ B ∧
        AffineVIOutput (A.map f) (f ∘ b) (G.map f) (f ∘ c) (u (Fin.last k))) :
    ∃ (k : Nat) (t : Fin (k + 1) → State K),
      Trace p (start [m, d] (qpInput A b G c)) k t ∧ k ≤ B ∧
      AffineVIOutput A b G c (t (Fin.last k)) := by
  obtain ⟨k, u, htrace, hkB, hout⟩ := hL ((isMonotoneMatrix_map_iff f hf G).mpr hG)
  have hstart : start [m, d] (qpInput (A.map f) (f ∘ b) (G.map f) (f ∘ c)) =
      mapState f (start [m, d] (qpInput A b G c)) := by
    rw [mapState_start, qpInput_map]
  rw [hstart] at htrace
  obtain ⟨t, ht, hmap⟩ := descends_trace f hf p (start [m, d] (qpInput A b G c)) htrace
  rw [← hmap (Fin.last k), affineVIOutput_map_iff f hf] at hout
  exact ⟨k, t, ht, hkB, hout⟩

/-- **Ordered-Field Convex QP Descent (`quadratic.tex` §6.3, preserving step bound `k ≤ B`)**:
Symmetry and positive semidefiniteness of `G` persist to `G.map f`, and any `k`-step execution
(`k ≤ B`) of a uniform Convex QP solver over `L` descends with identical step count `k ≤ B` to `K`. -/
theorem orderedFieldConvexQP_descent_of_extension (f : K →+* L) (hf : StrictMono f)
    (p : Program) {m d B : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    {G : Matrix (Fin d) (Fin d) K} (hSymm : G.IsSymm) (hPSD : IsMonotoneMatrix G)
    (c : Fin d → K)
    (hL : (G.map f).IsSymm → IsMonotoneMatrix (G.map f) →
      ∃ (k : Nat) (u : Fin (k + 1) → State L),
        Trace p (start [m, d] (qpInput (A.map f) (f ∘ b) (G.map f) (f ∘ c))) k u ∧ k ≤ B ∧
        ConvexQPOutput (A.map f) (f ∘ b) (G.map f) (f ∘ c) (u (Fin.last k))) :
    ∃ (k : Nat) (t : Fin (k + 1) → State K),
      Trace p (start [m, d] (qpInput A b G c)) k t ∧ k ≤ B ∧
      ConvexQPOutput A b G c (t (Fin.last k)) := by
  have hSymmL : (G.map f).IsSymm := by
    ext i j
    have := congrFun (congrFun hSymm.eq i) j
    exact congrArg f (by simpa [Matrix.transpose_apply] using this)
  obtain ⟨k, u, htrace, hkB, hout⟩ := hL hSymmL ((isMonotoneMatrix_map_iff f hf G).mpr hPSD)
  have hstart : start [m, d] (qpInput (A.map f) (f ∘ b) (G.map f) (f ∘ c)) =
      mapState f (start [m, d] (qpInput A b G c)) := by
    rw [mapState_start, qpInput_map]
  rw [hstart] at htrace
  obtain ⟨t, ht, hmap⟩ := descends_trace f hf p (start [m, d] (qpInput A b G c)) htrace
  rw [← hmap (Fin.last k), convexQPOutput_map_iff f hf] at hout
  exact ⟨k, t, ht, hkB, hout⟩

end FieldDescent

/-! ## Concrete Verified `OrderedFieldRAM` 1×1 LP Execution Witness -/

/-- Clean 12-instruction `OrderedFieldRAM` program for `1 × 1` linear feasibility `a * x ≤ b`. -/
def solve1x1LP : Program :=
  [ .addrConst 2 0,        -- pc 0: index[2] := 0
    .const 2 0,            -- pc 1: data[2] := 0
    .branchLT 0 2 8 3,     -- pc 2: if a < 0 jump 8
    .branchLT 2 0 8 4,     -- pc 3: if 0 < a jump 8 (else a = 0)
    .branchLT 1 2 10 5,    -- pc 4: if b < 0 jump 10 (else a = 0, 0 ≤ b)
    .const 0 0,            -- pc 5: data[0] := 0
    .halt 0,               -- pc 6: halt tag 0 (x = 0)
    .halt 0,               -- pc 7: padding
    .div 0 1 0,            -- pc 8: data[0] := b / a (a ≠ 0)
    .halt 0,               -- pc 9: halt tag 0 (x = b / a)
    .const 3 (-1),         -- pc 10: data[3] := -1
    .div 0 3 1,            -- pc 11: data[0] := -1 / b (a = 0, b < 0)
    .halt 1 ]              -- pc 12: halt tag 1 (y = -1 / b, b * y = -1)

/-- End-to-end RAM verification: `solve1x1LP` solves every `1 × 1` linear inequality `A x ≤ b`
over every ordered field `K` within `polyBound 8 1 (1 + 1)` steps and outputs a valid
`NormalizedLPFeasibilityOutput A b` (while commuting with `execInstr_map` and `step_map`). -/
theorem solve1x1LP_correct {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix (Fin 1) (Fin 1) K) (b : Fin 1 → K) :
    (∀ (L : Type*) [Field L] [LinearOrder L] [IsStrictOrderedRing L]
      (f : K →+* L), StrictMono f → ∀ (s : State K),
      step solve1x1LP (mapState f s) = (step solve1x1LP s).map (mapState f) ∧
      ∀ inst : Instr, execInstr inst (mapState f s) = (execInstr inst s).map (mapState f)) ∧
    ∃ (k : Nat) (t : Fin (k + 1) → State K),
      Trace solve1x1LP (start [1, 1] (lpInput A b)) k t ∧
      k ≤ polyBound 8 1 (1 + 1) ∧
      NormalizedLPFeasibilityOutput A b (t (Fin.last k)) := by
  refine ⟨fun _ _ _ _ f hf s => ⟨step_map f hf solve1x1LP s, fun inst => execInstr_map f hf inst s⟩,
    ?_⟩
  let a : K := A 0 0
  let b₀ : K := b 0
  have hinput : lpInput A b = [a, b₀] := by
    have hm : matrixEntries A = [a] := by
      unfold matrixEntries
      rw [List.ofFn_succ, List.ofFn_zero]
      simp [List.ofFn_succ, a]
    have hb : List.ofFn b = [b₀] := by
      simp [List.ofFn_succ, b₀]
    rw [lpInput, hm, hb]
    rfl
  let s₀ := start [1, 1] (lpInput A b)
  let s₁ := s₀.putIndex 2 0
  let s₂ := s₁.putData 2 (0 : K)
  have hstep0 : step solve1x1LP s₀ = some s₁ := rfl
  have hstep1 : step solve1x1LP s₁ = some s₂ := by
    simp [step, solve1x1LP, execInstr, s₁, s₂, s₀, start, State.putIndex]
  rcases lt_trichotomy a 0 with haneg | ha0 | hapos
  · -- Branch `a < 0`: 5 steps
    have hnot : a ≠ 0 := haneg.ne
    let s₃ : State K := { s₂ with pc := 8 }
    let s₄ := s₃.putData 0 (b₀ / a)
    let s₅ : State K := { s₄ with output := some 0 }
    have hstep2 : step solve1x1LP s₂ = some s₃ := by
      simp [step, solve1x1LP, execInstr, s₂, s₃, s₁, s₀, start, hinput,
        State.putData, State.putIndex, haneg]
    have hstep3 : step solve1x1LP s₃ = some s₄ := by
      simp [step, solve1x1LP, execInstr, s₃, s₄, s₂, s₁, s₀, start, hinput,
        State.putData, State.putIndex, hnot]
    have hstep4 : step solve1x1LP s₄ = some s₅ := rfl
    let t : Fin 6 → State K := ![s₀, s₁, s₂, s₃, s₄, s₅]
    have ht : Trace solve1x1LP s₀ 5 t := by
      refine ⟨rfl, fun i => ?_⟩
      fin_cases i
      · exact hstep0
      · exact hstep1
      · exact hstep2
      · exact hstep3
      · exact hstep4
    refine ⟨5, t, ht, by decide, ?_⟩
    refine Or.inl ⟨rfl, fun i => ?_⟩
    fin_cases i
    simp [t, Matrix.mulVec, dotProduct, readVector, s₅, s₄, State.putData, a, b₀,
      mul_div_cancel₀ _ hnot]
  · rcases lt_or_ge b₀ 0 with hbneg | hbpos
    · -- Branch `a = 0 ∧ b₀ < 0`: 8 steps
      have hbne : b₀ ≠ 0 := hbneg.ne
      let s₃ : State K := { s₂ with pc := 3 }
      let s₄ : State K := { s₃ with pc := 4 }
      let s₅ : State K := { s₄ with pc := 10 }
      let s₆ := s₅.putData 3 (-1 : K)
      let s₇ := s₆.putData 0 ((-1 : K) / b₀)
      let s₈ : State K := { s₇ with output := some 1 }
      have hstep2 : step solve1x1LP s₂ = some s₃ := by
        simp [step, solve1x1LP, execInstr, s₂, s₃, s₁, s₀, start, hinput,
          State.putData, State.putIndex, ha0]
      have hstep3 : step solve1x1LP s₃ = some s₄ := by
        simp [step, solve1x1LP, execInstr, s₃, s₄, s₂, s₁, s₀, start, hinput,
          State.putData, State.putIndex, ha0]
      have hstep4 : step solve1x1LP s₄ = some s₅ := by
        simp [step, solve1x1LP, execInstr, s₄, s₅, s₃, s₂, s₁, s₀, start, hinput,
          State.putData, State.putIndex, hbneg]
      have hstep5 : step solve1x1LP s₅ = some s₆ := by
        simp [step, solve1x1LP, execInstr, s₅, s₆, s₄, s₃, s₂, s₁, s₀, start, State.putData, State.putIndex]
      have hstep6 : step solve1x1LP s₆ = some s₇ := by
        simp [step, solve1x1LP, execInstr, s₆, s₇, s₅, s₄, s₃, s₂, s₁, s₀, start, hinput,
          State.putData, State.putIndex, hbne]
      have hstep7 : step solve1x1LP s₇ = some s₈ := rfl
      let t : Fin 9 → State K := ![s₀, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈]
      have ht : Trace solve1x1LP s₀ 8 t := by
        refine ⟨rfl, fun i => ?_⟩
        fin_cases i
        · exact hstep0
        · exact hstep1
        · exact hstep2
        · exact hstep3
        · exact hstep4
        · exact hstep5
        · exact hstep6
        · exact hstep7
      refine ⟨8, t, ht, by decide, ?_⟩
      have ht_last : t (Fin.last 8) = s₈ := rfl
      rw [ht_last]
      have hy0 : 0 ≤ readVector s₈ 0 1 := by
        intro i
        fin_cases i
        have hpos : 0 < (-1 : K) / b₀ := div_pos_of_neg_of_neg (by norm_num) hbneg
        simpa [readVector, s₈, s₇, State.putData] using hpos.le
      have hAy : A.transpose *ᵥ readVector s₈ 0 1 = 0 := by
        funext i
        fin_cases i
        have hA00 : A 0 0 = 0 := ha0
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hA00]
      have hby_eq : b ⬝ᵥ readVector s₈ 0 1 = -1 := by
        simp [dotProduct, readVector, s₈, s₇, State.putData,
          show b 0 = b₀ from rfl, mul_div_cancel₀ _ hbne]
      have hcard :
          (Finset.univ.filter fun i : Fin 1 => readVector s₈ 0 1 i ≠ 0).card ≤ A.rank + 1 := by
        have : (Finset.univ.filter fun i : Fin 1 => readVector s₈ 0 1 i ≠ 0).card ≤ 1 :=
          (Finset.card_le_univ _).trans (by simp)
        omega
      exact Or.inr ⟨rfl, ⟨hy0, hAy, by linarith, hcard⟩, hby_eq⟩
    · -- Branch `a = 0 ∧ 0 ≤ b₀`: 7 steps
      have hnot_bneg : ¬ (b₀ < 0) := not_lt_of_ge hbpos
      let s₃ : State K := { s₂ with pc := 3 }
      let s₄ : State K := { s₃ with pc := 4 }
      let s₅ : State K := { s₄ with pc := 5 }
      let s₆ := s₅.putData 0 (0 : K)
      let s₇ : State K := { s₆ with output := some 0 }
      have hstep2 : step solve1x1LP s₂ = some s₃ := by
        simp [step, solve1x1LP, execInstr, s₂, s₃, s₁, s₀, start, hinput,
          State.putData, State.putIndex, ha0]
      have hstep3 : step solve1x1LP s₃ = some s₄ := by
        simp [step, solve1x1LP, execInstr, s₃, s₄, s₂, s₁, s₀, start, hinput,
          State.putData, State.putIndex, ha0]
      have hstep4 : step solve1x1LP s₄ = some s₅ := by
        simp [step, solve1x1LP, execInstr, s₄, s₅, s₃, s₂, s₁, s₀, start, hinput,
          State.putData, State.putIndex, hnot_bneg]
      have hstep5 : step solve1x1LP s₅ = some s₆ := by
        simp [step, solve1x1LP, execInstr, s₅, s₆, s₄, s₃, s₂, s₁, s₀, start, State.putData, State.putIndex]
      have hstep6 : step solve1x1LP s₆ = some s₇ := rfl
      let t : Fin 8 → State K := ![s₀, s₁, s₂, s₃, s₄, s₅, s₆, s₇]
      have ht : Trace solve1x1LP s₀ 7 t := by
        refine ⟨rfl, fun i => ?_⟩
        fin_cases i
        · exact hstep0
        · exact hstep1
        · exact hstep2
        · exact hstep3
        · exact hstep4
        · exact hstep5
        · exact hstep6
      refine ⟨7, t, ht, by decide, ?_⟩
      refine Or.inl ⟨rfl, fun i => ?_⟩
      fin_cases i
      have hA00 : A 0 0 = 0 := ha0
      simpa [t, Matrix.mulVec, dotProduct, readVector, s₇, s₆, State.putData, hA00] using hbpos
  · -- Branch `0 < a`: 6 steps
    have hnot_neg : ¬ (a < 0) := not_lt_of_ge hapos.le
    have hnot : a ≠ 0 := hapos.ne'
    let s₃ : State K := { s₂ with pc := 3 }
    let s₄ : State K := { s₃ with pc := 8 }
    let s₅ := s₄.putData 0 (b₀ / a)
    let s₆ : State K := { s₅ with output := some 0 }
    have hstep2 : step solve1x1LP s₂ = some s₃ := by
      simp [step, solve1x1LP, execInstr, s₂, s₃, s₁, s₀, start, hinput,
        State.putData, State.putIndex, hnot_neg]
    have hstep3 : step solve1x1LP s₃ = some s₄ := by
      simp [step, solve1x1LP, execInstr, s₃, s₄, s₂, s₁, s₀, start, hinput,
        State.putData, State.putIndex, hapos]
    have hstep4 : step solve1x1LP s₄ = some s₅ := by
      simp [step, solve1x1LP, execInstr, s₄, s₅, s₃, s₂, s₁, s₀, start, hinput,
        State.putData, State.putIndex, hnot]
    have hstep5 : step solve1x1LP s₅ = some s₆ := rfl
    let t : Fin 7 → State K := ![s₀, s₁, s₂, s₃, s₄, s₅, s₆]
    have ht : Trace solve1x1LP s₀ 6 t := by
      refine ⟨rfl, fun i => ?_⟩
      fin_cases i
      · exact hstep0
      · exact hstep1
      · exact hstep2
      · exact hstep3
      · exact hstep4
      · exact hstep5
    refine ⟨6, t, ht, by decide, ?_⟩
    refine Or.inl ⟨rfl, fun i => ?_⟩
    fin_cases i
    simp [t, Matrix.mulVec, dotProduct, readVector, s₆, s₅, State.putData, a, b₀,
      mul_div_cancel₀ _ hnot]

/-- Verified rational bit-bound witness exercising `scalarBound`, `ratBits`, and `totalBits`. -/
theorem start_rational_scalarBound_witness {m d : Nat}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    scalarBound (polyBound 1 1 (totalBits (lpInput A b) + 3))
      (start [m, d] (lpInput A b)) := by
  intro j
  simp only [start, polyBound, pow_one, one_mul]
  cases h : (lpInput A b)[j]? with
  | none =>
    have h0 : ratBits (0 : ℚ) = 3 := by decide
    simp [h0]
  | some q =>
    have hmem : q ∈ lpInput A b := List.mem_of_getElem? h
    have hle : ratBits q ≤ totalBits (lpInput A b) :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) (ratBits q) (List.mem_map_of_mem hmem)
    simp only [Option.getD_some]
    omega

/-! ## Flagship Strongly Polynomial Complexity Statements (`Type 0` for `#frontier`) -/

/-- **Smale's 9th Problem over Arbitrary Ordered Fields (`Theorem 1.1` / `Specification.lean`)**:
One uniform `OrderedFieldRAM` program decides linear feasibility `A x ≤ b` (returning a feasible
point or a normalized `(rank A + 1)`-sparse Farkas certificate) in `poly(m + d)` steps over every
ordered field `K : Type`. -/
def StronglyPolynomialOrderedFieldLPFeasibility : Prop :=
  ∃ (p : Program) (c e : Nat),
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∀ (m d : Nat), 0 < m → 0 < d →
        ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K),
          ∃ (k : Nat) (t : Fin (k + 1) → State K),
            Trace p (start [m, d] (lpInput A b)) k t ∧
            k ≤ polyBound c e (m + d) ∧
            NormalizedLPFeasibilityOutput A b (t (Fin.last k))

/-- **Smale's 9th Problem over `ℝ` (`Theorem 1.1`, Feasibility)**:
One uniform `OrderedFieldRAM` program decides real linear feasibility `A x ≤ b` over `ℝ` (returning
a primal witness or normalized `(rank A + 1)`-sparse Farkas certificate) in `poly(m + d)` steps. -/
def StronglyPolynomialRealLPFeasibility : Prop :=
  ∃ (p : Program) (c e : Nat),
    ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ),
        ∃ (k : Nat) (t : Fin (k + 1) → State ℝ),
          Trace p (start [m, d] (lpInput A b)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          NormalizedLPFeasibilityOutput A b (t (Fin.last k))

/-- **Smale's 9th Problem over `ℝ` (`Theorem 1.1`, Linear Optimization)**:
One uniform `OrderedFieldRAM` program solves real linear optimization `max {cᵀ x : A x ≤ b}` over
`ℝ` (returning a sparse infeasibility certificate, a primal-dual optimal pair, or an unboundedness
ray) in `poly(m + d)` steps. -/
def StronglyPolynomialRealLPOptimization : Prop :=
  ∃ (p : Program) (c e : Nat),
    ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (obj : Fin d → ℝ),
        ∃ (k : Nat) (t : Fin (k + 1) → State ℝ),
          Trace p (start [m, d] (lpOptInput A b obj)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          LPOptimizationOutput A b obj (t (Fin.last k))

/-- **Strongly Polynomial Rational Monotone Linear Complementarity (`Theorem 6.1` over `ℚ`)**:
One uniform `OrderedFieldRAM` program solves every rational monotone LCP (`M + Mᵀ ⪰ 0`) in
`poly(N)` arithmetic steps with intermediate bit lengths bounded polynomially in total input bit
size, returning an exact LCP solution or dual infeasibility certificate. -/
def StronglyPolynomialRationalMonotoneLCP : Prop :=
  ∃ (p : Program) (c e bC bE : Nat),
    ∀ (N : Nat), 0 < N →
      ∀ (M : Matrix (Fin N) (Fin N) ℚ) (q : Fin N → ℚ),
        IsMonotoneMatrix M →
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace p (start [N] (lcpInput M q)) k t ∧
          k ≤ polyBound c e N ∧
          (∀ i, scalarBound (polyBound bC bE (totalBits (lcpInput M q))) (t i)) ∧
          MonotoneLCPOutput M q (t (Fin.last k))

/-- **Strongly Polynomial Real Monotone Linear Complementarity (`Theorem 6.1` over `ℝ`)**:
One uniform `OrderedFieldRAM` program solves every real monotone LCP (`M + Mᵀ ⪰ 0`) in `poly(N)`
steps over `ℝ`, returning an exact LCP solution or dual infeasibility certificate. -/
def StronglyPolynomialRealMonotoneLCP : Prop :=
  ∃ (p : Program) (c e : Nat),
    ∀ (N : Nat), 0 < N →
      ∀ (M : Matrix (Fin N) (Fin N) ℝ) (q : Fin N → ℝ),
        IsMonotoneMatrix M →
        ∃ (k : Nat) (t : Fin (k + 1) → State ℝ),
          Trace p (start [N] (lcpInput M q)) k t ∧
          k ≤ polyBound c e N ∧
          MonotoneLCPOutput M q (t (Fin.last k))

/-- **Strongly Polynomial Monotone Linear Complementarity over Arbitrary Ordered Fields
(`Theorem 6.1` + `§6.3` Ordered-Field Transfer)**:
One uniform `OrderedFieldRAM` program solves every monotone LCP in `poly(N)` steps over every
ordered field `K : Type`. -/
def StronglyPolynomialOrderedFieldMonotoneLCP : Prop :=
  ∃ (p : Program) (c e : Nat),
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∀ (N : Nat), 0 < N →
        ∀ (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K),
          IsMonotoneMatrix M →
          ∃ (k : Nat) (t : Fin (k + 1) → State K),
            Trace p (start [N] (lcpInput M q)) k t ∧
            k ≤ polyBound c e N ∧
            MonotoneLCPOutput M q (t (Fin.last k))

/-- **Strongly Polynomial Real Monotone Affine Variational Inequalities (`Corollary 6.2(1)`)**:
One uniform `OrderedFieldRAM` program solves every monotone affine variational inequality on a real
polyhedron `P = {x ∈ ℝ^d : A x ≤ b}` in `poly(m + d)` steps. -/
def StronglyPolynomialRealAffineVI : Prop :=
  ∃ (p : Program) (c e : Nat),
    ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
        (G : Matrix (Fin d) (Fin d) ℝ) (cVec : Fin d → ℝ),
        IsMonotoneMatrix G →
        ∃ (k : Nat) (t : Fin (k + 1) → State ℝ),
          Trace p (start [m, d] (qpInput A b G cVec)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          AffineVIOutput A b G cVec (t (Fin.last k))

/-- **Strongly Polynomial Rational Convex Quadratic Programming (`Corollary 6.2(2)` over `ℚ`)**:
One uniform `OrderedFieldRAM` program solves general rational convex quadratic programming
`min {(1/2) xᵀ G x + cᵀ x : A x ≤ b}` (`G` symmetric PSD) in `poly(m + d)` arithmetic steps and
polynomial bit size, returning an exact primal-KKT optimum, sparse infeasibility certificate, or
quadratic recession ray. -/
def StronglyPolynomialRationalConvexQP : Prop :=
  ∃ (p : Program) (c e bC bE : Nat),
    ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
        (G : Matrix (Fin d) (Fin d) ℚ) (cVec : Fin d → ℚ),
        G.IsSymm → IsMonotoneMatrix G →
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace p (start [m, d] (qpInput A b G cVec)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          (∀ i, scalarBound (polyBound bC bE (totalBits (qpInput A b G cVec))) (t i)) ∧
          ConvexQPOutput A b G cVec (t (Fin.last k))

/-- **Strongly Polynomial Real Convex Quadratic Programming (`Corollary 6.2(2)` over `ℝ`)**:
One uniform `OrderedFieldRAM` program solves general real convex quadratic programming
`min {(1/2) xᵀ G x + cᵀ x : A x ≤ b}` (`G` symmetric PSD) in `poly(m + d)` steps over `ℝ`. -/
def StronglyPolynomialRealConvexQP : Prop :=
  ∃ (p : Program) (c e : Nat),
    ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
        (G : Matrix (Fin d) (Fin d) ℝ) (cVec : Fin d → ℝ),
        G.IsSymm → IsMonotoneMatrix G →
        ∃ (k : Nat) (t : Fin (k + 1) → State ℝ),
          Trace p (start [m, d] (qpInput A b G cVec)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          ConvexQPOutput A b G cVec (t (Fin.last k))

/-- **Strongly Polynomial Single Lorentz / Second-Order Cone Feasibility (`Corollary 6.3`)**:
One uniform `OrderedFieldRAM` program decides real feasibility of `A x ≤ b` together with a single
Lorentz constraint `‖F x + f₀‖₂ ≤ hᵀ x + h₀` in `poly(m + k + d)` steps over `ℝ`, returning a
feasible point when feasible. -/
def StronglyPolynomialRealSingleLorentzFeasibility : Prop :=
  ∃ (p : Program) (c e : Nat),
    ∀ (m k d : Nat), 0 < m → 0 < k → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
        (F : Matrix (Fin k) (Fin d) ℝ) (f₀ : Fin k → ℝ) (h : Fin d → ℝ) (h₀ : ℝ),
        ∃ (steps : Nat) (t : Fin (steps + 1) → State ℝ),
          Trace p (start [m, k, d] (singleLorentzInput A b F f₀ h h₀)) steps t ∧
          steps ≤ polyBound c e (m + k + d) ∧
          SingleLorentzDecisionOutput A b F f₀ h h₀ (t (Fin.last steps))

/-- **Strongly Polynomial Rational Single Lorentz Feasibility (`Corollary 6.3` over `ℚ`)**:
One uniform `OrderedFieldRAM` program decides rational single-Lorentz feasibility in
`poly(m + k + d)` steps and polynomial intermediate bit size, returning an exact rational witness
when feasible. -/
def StronglyPolynomialRationalSingleLorentzFeasibility : Prop :=
  ∃ (p : Program) (c e bC bE : Nat),
    ∀ (m k d : Nat), 0 < m → 0 < k → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
        (F : Matrix (Fin k) (Fin d) ℚ) (f₀ : Fin k → ℚ) (h : Fin d → ℚ) (h₀ : ℚ),
        ∃ (steps : Nat) (t : Fin (steps + 1) → State ℚ),
          Trace p (start [m, k, d] (singleLorentzInput A b F f₀ h h₀)) steps t ∧
          steps ≤ polyBound c e (m + k + d) ∧
          (∀ i, scalarBound (polyBound bC bE (totalBits (singleLorentzInput A b F f₀ h h₀))) (t i)) ∧
          SingleLorentzDecisionOutput A b F f₀ h h₀ (t (Fin.last steps))

/-- **Strongly Polynomial Ordered-Field Single Lorentz Feasibility (`Corollary 6.3` over `K`)**:
One uniform `OrderedFieldRAM` program decides single-Lorentz feasibility in `poly(m + k + d)` steps
over every ordered field `K : Type`. -/
def StronglyPolynomialOrderedFieldSingleLorentzFeasibility : Prop :=
  ∃ (p : Program) (c e : Nat),
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∀ (m k d : Nat), 0 < m → 0 < k → 0 < d →
        ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
          (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K),
          ∃ (steps : Nat) (t : Fin (steps + 1) → State K),
            Trace p (start [m, k, d] (singleLorentzInput A b F f₀ h h₀)) steps t ∧
            steps ≤ polyBound c e (m + k + d) ∧
            SingleLorentzDecisionOutput A b F f₀ h h₀ (t (Fin.last steps))

/-- Specialization from arbitrary ordered fields to `ℝ` for LP feasibility. -/
theorem stronglyPolynomialRealLPFeasibility_of_orderedField
    (h : StronglyPolynomialOrderedFieldLPFeasibility) :
    StronglyPolynomialRealLPFeasibility := by
  obtain ⟨p, c, e, hp⟩ := h
  exact ⟨p, c, e, hp ℝ⟩

/-- Specialization from arbitrary ordered fields to `ℝ` for Monotone LCP. -/
theorem stronglyPolynomialRealMonotoneLCP_of_orderedField
    (h : StronglyPolynomialOrderedFieldMonotoneLCP) :
    StronglyPolynomialRealMonotoneLCP := by
  obtain ⟨p, c, e, hp⟩ := h
  exact ⟨p, c, e, hp ℝ⟩


/-- **Strongly Polynomial Rational Linear Feasibility (`Theorem 1.1` over `ℚ`)**:
One uniform `OrderedFieldRAM` program decides rational linear feasibility `A x ≤ b` in `poly(m + d)`
steps and polynomial bit size. -/
def StronglyPolynomialRationalLPFeasibility : Prop :=
  ∃ (p : Program) (c e bC bE : Nat),
    ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace p (start [m, d] (lpInput A b)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          (∀ i, scalarBound (polyBound bC bE (totalBits (lpInput A b))) (t i)) ∧
          LPFeasibilityOutput A b (t (Fin.last k))

/-- **Strongly Polynomial Rational Linear Optimization (`Corollary 1.2` over `ℚ`)**:
One uniform `OrderedFieldRAM` program solves rational linear optimization `max {cᵀ x : A x ≤ b}` in
`poly(m + d)` steps and polynomial intermediate bit size. -/
def StronglyPolynomialRationalLPOptimization : Prop :=
  ∃ (p : Program) (c e bC bE : Nat),
    ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (obj : Fin d → ℚ),
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace p (start [m, d] (lpOptInput A b obj)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          (∀ i, scalarBound (polyBound bC bE (totalBits (lpOptInput A b obj))) (t i)) ∧
          LPOptimizationOutput A b obj (t (Fin.last k))

/-- **Strongly Polynomial Ordered-Field Linear Optimization (`Corollary 1.2` over ordered fields)**:
One uniform `OrderedFieldRAM` program solves linear optimization `max {cᵀ x : A x ≤ b}` in
`poly(m + d)` steps over every ordered field `K : Type`. -/
def StronglyPolynomialOrderedFieldLPOptimization : Prop :=
  ∃ (p : Program) (c e : Nat),
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∀ (m d : Nat), 0 < m → 0 < d →
        ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (obj : Fin d → K),
          ∃ (k : Nat) (t : Fin (k + 1) → State K),
            Trace p (start [m, d] (lpOptInput A b obj)) k t ∧
            k ≤ polyBound c e (m + d) ∧
            LPOptimizationOutput A b obj (t (Fin.last k))

/-- **Strongly Polynomial Rational Monotone Affine Variational Inequalities (`Corollary 6.2(1)` over `ℚ`)**:
One uniform `OrderedFieldRAM` program solves rational monotone AVIs on `P = {x ∈ ℚ^d : A x ≤ b}` in
`poly(m + d)` steps and polynomial bit size. -/
def StronglyPolynomialRationalAffineVI : Prop :=
  ∃ (p : Program) (c e bC bE : Nat),
    ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
        (G : Matrix (Fin d) (Fin d) ℚ) (cVec : Fin d → ℚ),
        IsMonotoneMatrix G →
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace p (start [m, d] (qpInput A b G cVec)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          (∀ i, scalarBound (polyBound bC bE (totalBits (qpInput A b G cVec))) (t i)) ∧
          AffineVIOutput A b G cVec (t (Fin.last k))

/-- **Strongly Polynomial Ordered-Field Monotone Affine Variational Inequalities
(`Corollary 6.2(1)` + `§6.3` Ordered-Field Transfer)**:
One uniform `OrderedFieldRAM` program solves every monotone AVI on `P = {x ∈ K^d : A x ≤ b}` in
`poly(m + d)` steps over every ordered field `K : Type`. -/
def StronglyPolynomialOrderedFieldAffineVI : Prop :=
  ∃ (p : Program) (c e : Nat),
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∀ (m d : Nat), 0 < m → 0 < d →
        ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
          (G : Matrix (Fin d) (Fin d) K) (cVec : Fin d → K),
          IsMonotoneMatrix G →
          ∃ (k : Nat) (t : Fin (k + 1) → State K),
            Trace p (start [m, d] (qpInput A b G cVec)) k t ∧
            k ≤ polyBound c e (m + d) ∧
            AffineVIOutput A b G cVec (t (Fin.last k))

/-- **Strongly Polynomial Ordered-Field Convex Quadratic Programming
(`Corollary 6.2(2)` + `§6.3` Ordered-Field Transfer)**:
One uniform `OrderedFieldRAM` program solves general convex quadratic programming
`min {(1/2) xᵀ G x + cᵀ x : A x ≤ b}` in `poly(m + d)` steps over every ordered field `K : Type`. -/
def StronglyPolynomialOrderedFieldConvexQP : Prop :=
  ∃ (p : Program) (c e : Nat),
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∀ (m d : Nat), 0 < m → 0 < d →
        ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
          (G : Matrix (Fin d) (Fin d) K) (cVec : Fin d → K),
          G.IsSymm → IsMonotoneMatrix G →
          ∃ (k : Nat) (t : Fin (k + 1) → State K),
            Trace p (start [m, d] (qpInput A b G cVec)) k t ∧
            k ≤ polyBound c e (m + d) ∧
            ConvexQPOutput A b G cVec (t (Fin.last k))

end TruthMines.StronglyPolynomialConvexOptimization

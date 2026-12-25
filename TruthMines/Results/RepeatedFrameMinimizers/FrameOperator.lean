module

public import TruthMines.Results.RepeatedFrameMinimizers.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Frame Operators, Rank-One Projectors, Spectral Bounds, and Anchor Geometry

This module develops the finite-dimensional linear algebra over any `[RCLike 𝕜]` (`𝕜 = ℝ` or `ℂ`)
used to prove the quadratic rounding inequality:

* `projMatrix x`: the rank-1 Hermitian projector `x x*` for `x ∈ EuclideanSpace 𝕜 (Fin d)`.
* `frameOp X`: the frame operator `S = ∑ i, P_{X i}` and subset frame operator `frameOpOn s X`.
* `frobSq A`: squared Frobenius norm `∑ a, ∑ b, ‖A a b‖² = re (trace (Aᴴ * A))`, plus the
  Frobenius triangle inequality `sqrt_frobSq_add_le`.
* `hermitian_eq_sum_projMatrix`: spectral rank-1 decomposition `A = ∑ j, λ_j P_{e_j}` for any
  Hermitian matrix `A`, giving `re (trace (A * A)) = ∑ j, λ_j²` and the quadratic-form bound
  `hermitian_abs_quadForm_le_sqrt_frobSq` (`|re ⟪v, A v⟫| ≤ √(frobSq A)` for unit `v`).
* `frobSq_centered_frameOp` and `welch_bound`: exact centered Frobenius identity
  `frobSq (S - (N / d) I) = F_2(X) - N² / d` and the quadratic Welch bound `N² / d ≤ F_2(X)`.
* `sqrt_one_sub_sqOverlap_triangle`: elementary triangle inequality
  `√(1 - s(x, y)) ≤ √(1 - s(x, a)) + √(1 - s(a, y))` from `frobSq (P_x - P_y) = 2 (1 - s(x, y))`.
* `linearIndependent_of_pairwise_low` and `sum_sqOverlap_anchors_ge`: off-diagonal quadratic-form
  bounds proving that pairwise-`ζ`-low unit vectors (with `(m - 1) ζ < 1`) are linearly independent
  (hence at most `d` in number), and that no unit vector can be `ζ`-low to all `d` pairwise-`ζ`-low
  anchors (when `d ζ² < 1 - (d - 1) ζ`).
-/

open scoped BigOperators RealInnerProductSpace Matrix

@[expose] public section

namespace TruthMines.Results.RepeatedFrameMinimizers

/-! ### Rank-one projectors, quadratic forms, and Frobenius norm -/

/-- Rank-1 matrix `P_x = x x*` in standard coordinates on `Fin d`. -/
def projMatrix {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (x : EuclideanSpace 𝕜 (Fin d)) :
    Matrix (Fin d) (Fin d) 𝕜 :=
  Matrix.of fun a b ↦ x.ofLp a * star (x.ofLp b)

/-- Frame operator `S = ∑ i, P_{X i}` of a configuration `X`. -/
def frameOp {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ} (X : Fin N → EuclideanSpace 𝕜 (Fin d)) :
    Matrix (Fin d) (Fin d) 𝕜 :=
  ∑ i : Fin N, projMatrix (X i)

/-- Partial frame operator `S_s = ∑ i ∈ s, P_{X i}` restricted to an index finset `s`. -/
def frameOpOn {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ} (s : Finset (Fin N))
    (X : Fin N → EuclideanSpace 𝕜 (Fin d)) : Matrix (Fin d) (Fin d) 𝕜 :=
  ∑ i ∈ s, projMatrix (X i)

/-- Quadratic form `⟪v, A v⟫` of a matrix `A` acting on `EuclideanSpace 𝕜 (Fin d)`. -/
def quadForm {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (A : Matrix (Fin d) (Fin d) 𝕜)
    (v : EuclideanSpace 𝕜 (Fin d)) : 𝕜 :=
  @inner 𝕜 _ _ v (WithLp.toLp 2 (A.mulVec v.ofLp))

/-- Squared Frobenius norm `‖A‖_F² = ∑ a, ∑ b, ‖A a b‖²`. -/
noncomputable def frobSq {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (A : Matrix (Fin d) (Fin d) 𝕜) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, ‖A a b‖ ^ (2 : ℕ)

@[simp]
lemma projMatrix_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (x : EuclideanSpace 𝕜 (Fin d)) (a b : Fin d) :
    projMatrix x a b = x.ofLp a * star (x.ofLp b) := rfl

lemma projMatrix_isHermitian {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (x : EuclideanSpace 𝕜 (Fin d)) :
    (projMatrix x).IsHermitian := by
  ext a b
  simp [Matrix.conjTranspose_apply, projMatrix, mul_comm]

lemma projMatrix_mulVec {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (x v : EuclideanSpace 𝕜 (Fin d)) :
    (projMatrix x).mulVec v.ofLp = ((@inner 𝕜 _ _ x v) • x).ofLp := by
  ext a
  rw [Matrix.mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [projMatrix, Matrix.of_apply, smul_eq_mul, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

lemma quadForm_projMatrix {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (x v : EuclideanSpace 𝕜 (Fin d)) :
    quadForm (projMatrix x) v = ((sqOverlap x v : ℝ) : 𝕜) := by
  unfold quadForm
  rw [projMatrix_mulVec, WithLp.toLp_ofLp, inner_smul_right, ← inner_conj_symm v x,
    mul_comm, RCLike.conj_mul, ← RCLike.ofReal_pow]
  rfl

lemma quadForm_projMatrix_re {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (x v : EuclideanSpace 𝕜 (Fin d)) :
    RCLike.re (quadForm (projMatrix x) v) = sqOverlap x v := by
  rw [quadForm_projMatrix, RCLike.ofReal_re]

lemma trace_projMatrix {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (x : EuclideanSpace 𝕜 (Fin d)) :
    (projMatrix x).trace = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
  rw [Matrix.trace]
  have h1 : (∑ a : Fin d, Matrix.diag (projMatrix x) a) = @inner 𝕜 _ _ x x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rfl
  rw [h1, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

lemma trace_projMatrix_mul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (x y : EuclideanSpace 𝕜 (Fin d)) :
    (projMatrix x * projMatrix y).trace = ((sqOverlap x y : ℝ) : 𝕜) := by
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, projMatrix, Matrix.of_apply]
  have hfact :
      (∑ a : Fin d, ∑ b : Fin d, x.ofLp a * star (x.ofLp b) * (y.ofLp b * star (y.ofLp a))) =
      (∑ a : Fin d, x.ofLp a * star (y.ofLp a)) * (∑ b : Fin d, y.ofLp b * star (x.ofLp b)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hfact]
  have h1 : (∑ a : Fin d, x.ofLp a * star (y.ofLp a)) = @inner 𝕜 _ _ y x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; rfl
  have h2 : (∑ b : Fin d, y.ofLp b * star (x.ofLp b)) = @inner 𝕜 _ _ x y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; rfl
  rw [h1, h2, ← inner_conj_symm y x, RCLike.conj_mul, ← RCLike.ofReal_pow]
  rfl

lemma trace_mul_projMatrix {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) 𝕜) (x : EuclideanSpace 𝕜 (Fin d)) :
    (A * projMatrix x).trace = quadForm A x := by
  rw [Matrix.trace, quadForm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Matrix.diag, Matrix.mul_apply, projMatrix, Matrix.of_apply, Matrix.mulVec,
    dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

lemma quadForm_add {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (A B : Matrix (Fin d) (Fin d) 𝕜)
    (v : EuclideanSpace 𝕜 (Fin d)) :
    quadForm (A + B) v = quadForm A v + quadForm B v := by
  unfold quadForm
  rw [Matrix.add_mulVec, WithLp.toLp_add, inner_add_right]

lemma quadForm_sub {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (A B : Matrix (Fin d) (Fin d) 𝕜)
    (v : EuclideanSpace 𝕜 (Fin d)) :
    quadForm (A - B) v = quadForm A v - quadForm B v := by
  unfold quadForm
  rw [Matrix.sub_mulVec, WithLp.toLp_sub, inner_sub_right]

lemma matrix_smul_mulVec {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (c : 𝕜) (A : Matrix (Fin d) (Fin d) 𝕜)
    (v : Fin d → 𝕜) :
    (c • A).mulVec v = c • A.mulVec v := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

lemma quadForm_smul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (c : 𝕜) (A : Matrix (Fin d) (Fin d) 𝕜)
    (v : EuclideanSpace 𝕜 (Fin d)) :
    quadForm (c • A) v = c * quadForm A v := by
  unfold quadForm
  rw [matrix_smul_mulVec, WithLp.toLp_smul, inner_smul_right]

lemma quadForm_one {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (v : EuclideanSpace 𝕜 (Fin d)) :
    quadForm (1 : Matrix (Fin d) (Fin d) 𝕜) v = ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
  unfold quadForm
  rw [Matrix.one_mulVec, WithLp.toLp_ofLp, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

lemma quadForm_sum {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) 𝕜) (v : EuclideanSpace 𝕜 (Fin d)) :
    quadForm (∑ i ∈ s, f i) v = ∑ i ∈ s, quadForm (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadForm]
  | insert a s ha ih => rw [Finset.sum_insert ha, quadForm_add, ih, Finset.sum_insert ha]

lemma frobSq_nonneg {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (A : Matrix (Fin d) (Fin d) 𝕜) :
    0 ≤ frobSq A := by
  unfold frobSq
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma frobSq_eq_trace_conjTranspose_mul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) 𝕜) :
    ((frobSq A : ℝ) : 𝕜) = (Aᴴ * A).trace := by
  unfold frobSq
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]

lemma frobSq_hermitian_eq_trace_sq {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) :
    frobSq A = RCLike.re (A * A).trace := by
  have h := congrArg RCLike.re (frobSq_eq_trace_conjTranspose_mul A)
  rw [RCLike.ofReal_re, hA.eq] at h
  exact h

/-- Frobenius triangle inequality `√‖A + B‖_F² ≤ √‖A‖_F² + √‖B‖_F²`. -/
lemma sqrt_frobSq_add_le {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (A B : Matrix (Fin d) (Fin d) 𝕜) :
    Real.sqrt (frobSq (A + B)) ≤ Real.sqrt (frobSq A) + Real.sqrt (frobSq B) := by
  let uA : EuclideanSpace 𝕜 (Fin d × Fin d) := WithLp.toLp 2 (fun p : Fin d × Fin d ↦ A p.1 p.2)
  let uB : EuclideanSpace 𝕜 (Fin d × Fin d) := WithLp.toLp 2 (fun p : Fin d × Fin d ↦ B p.1 p.2)
  have hnorm : ∀ M : Matrix (Fin d) (Fin d) 𝕜,
      ‖(WithLp.toLp 2 (fun p : Fin d × Fin d ↦ M p.1 p.2) : EuclideanSpace 𝕜 (Fin d × Fin d))‖ =
      Real.sqrt (frobSq M) := by
    intro M
    rw [EuclideanSpace.norm_eq]
    congr 1
    unfold frobSq
    rw [← Fintype.sum_prod_type']
  have hsum : uA + uB = WithLp.toLp 2 (fun p : Fin d × Fin d ↦ (A + B) p.1 p.2) := by
    ext ⟨a, b⟩; rfl
  have htri := norm_add_le uA uB
  rw [hsum, hnorm (A + B), hnorm A, hnorm B] at htri
  exact htri

lemma sqrt_frobSq_sum_le {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) 𝕜) :
    Real.sqrt (frobSq (∑ i ∈ s, f i)) ≤ ∑ i ∈ s, Real.sqrt (frobSq (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [frobSq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sqrt_frobSq_add_le _ _).trans (add_le_add le_rfl ih)

/-! ### Frame operator basic identities -/

lemma frameOpOn_isHermitian {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ} (s : Finset (Fin N))
    (X : Fin N → EuclideanSpace 𝕜 (Fin d)) : (frameOpOn s X).IsHermitian := by
  unfold frameOpOn
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.isHermitian_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (projMatrix_isHermitian (X a)).add ih

lemma frameOp_isHermitian {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (X : Fin N → EuclideanSpace 𝕜 (Fin d)) : (frameOp X).IsHermitian :=
  frameOpOn_isHermitian Finset.univ X

lemma quadForm_frameOpOn_re {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ} (s : Finset (Fin N))
    (X : Fin N → EuclideanSpace 𝕜 (Fin d)) (v : EuclideanSpace 𝕜 (Fin d)) :
    RCLike.re (quadForm (frameOpOn s X) v) = ∑ i ∈ s, sqOverlap (X i) v := by
  unfold frameOpOn
  rw [quadForm_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ quadForm_projMatrix_re (X i) v

lemma quadForm_frameOp_re {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (X : Fin N → EuclideanSpace 𝕜 (Fin d)) (v : EuclideanSpace 𝕜 (Fin d)) :
    RCLike.re (quadForm (frameOp X) v) = ∑ i : Fin N, sqOverlap (X i) v :=
  quadForm_frameOpOn_re Finset.univ X v

lemma trace_frameOpOn {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ} (s : Finset (Fin N))
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} (hX : IsUnitConfig X) :
    (frameOpOn s X).trace = (s.card : 𝕜) := by
  unfold frameOpOn
  rw [Matrix.trace_sum]
  have h1 : ∀ i ∈ s, (projMatrix (X i)).trace = (1 : 𝕜) := fun i _ ↦ by
    rw [trace_projMatrix, hX i]; norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma trace_frameOp {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} (hX : IsUnitConfig X) :
    (frameOp X).trace = (N : 𝕜) := by
  simpa [frameOp, frameOpOn, Fintype.card_fin] using trace_frameOpOn Finset.univ hX

lemma trace_frameOpOn_sq_re {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ} (s : Finset (Fin N))
    (X : Fin N → EuclideanSpace 𝕜 (Fin d)) :
    RCLike.re ((frameOpOn s X * frameOpOn s X).trace) =
      ∑ i ∈ s, ∑ j ∈ s, sqOverlap (X i) (X j) := by
  unfold frameOpOn
  rw [Finset.sum_mul, Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [trace_projMatrix_mul, RCLike.ofReal_re]

lemma trace_frameOp_sq_re {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (X : Fin N → EuclideanSpace 𝕜 (Fin d)) :
    RCLike.re ((frameOp X * frameOp X).trace) = framePotential 2 X := by
  rw [framePotential_two_eq_sum_sqOverlap]
  exact trace_frameOpOn_sq_re Finset.univ X

/-! ### Spectral rank-1 decomposition for Hermitian matrices -/

/-- Spectral decomposition of a Hermitian matrix `A` as a weighted sum of rank-1 projectors onto its
orthonormal eigenbasis. -/
theorem hermitian_eq_sum_projMatrix {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) :
    A = ∑ j : Fin d, ((hA.eigenvalues j : 𝕜) • projMatrix (hA.eigenvectorBasis j)) := by
  set B : Matrix (Fin d) (Fin d) 𝕜 :=
    ∑ j : Fin d, ((hA.eigenvalues j : 𝕜) • projMatrix (hA.eigenvectorBasis j))
  have hmul_basis : ∀ k : Fin d,
      A.mulVec (hA.eigenvectorBasis k).ofLp = B.mulVec (hA.eigenvectorBasis k).ofLp := by
    intro k
    rw [hA.mulVec_eigenvectorBasis k]
    have hB : B.mulVec (hA.eigenvectorBasis k).ofLp =
        ∑ j : Fin d, (hA.eigenvalues j : 𝕜) •
          ((projMatrix (hA.eigenvectorBasis j)).mulVec (hA.eigenvectorBasis k).ofLp) := by
      simp only [B, Matrix.sum_mulVec, matrix_smul_mulVec]
    rw [hB]
    have hterm : ∀ j : Fin d,
        (hA.eigenvalues j : 𝕜) •
          ((projMatrix (hA.eigenvectorBasis j)).mulVec (hA.eigenvectorBasis k).ofLp) =
        if j = k then ((hA.eigenvalues k : ℝ) • (hA.eigenvectorBasis k)).ofLp else 0 := by
      intro j
      rw [projMatrix_mulVec]
      by_cases hjk : j = k
      · subst hjk
        rw [orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal]
        simp
      · rw [orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal]
        simp [hjk]
    simp_rw [hterm]
    simp
  have hmul_all : ∀ v : EuclideanSpace 𝕜 (Fin d), A.mulVec v.ofLp = B.mulVec v.ofLp := by
    intro v
    have hv := (hA.eigenvectorBasis.sum_repr' v).symm
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hmul_basis k]
  ext a b
  let eb : EuclideanSpace 𝕜 (Fin d) := EuclideanSpace.basisFun (Fin d) 𝕜 b
  have h := congrFun (hmul_all eb) a
  have heb : eb.ofLp = Pi.single b 1 := by
    ext i
    simp [eb, EuclideanSpace.basisFun_apply, Pi.single_apply, eq_comm]
  rw [heb, Matrix.mulVec_single, Matrix.mulVec_single] at h
  simpa using h

lemma hermitian_quadForm_re {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (v : EuclideanSpace 𝕜 (Fin d)) :
    RCLike.re (quadForm A v) = ∑ j : Fin d, hA.eigenvalues j * sqOverlap (hA.eigenvectorBasis j) v := by
  conv_lhs => rw [hermitian_eq_sum_projMatrix hA]
  rw [quadForm_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [quadForm_smul, quadForm_projMatrix, ← RCLike.ofReal_mul, RCLike.ofReal_re]

lemma hermitian_frobSq_eq_sum_eigenvalues_sq {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) :
    frobSq A = ∑ j : Fin d, (hA.eigenvalues j) ^ 2 := by
  rw [frobSq_hermitian_eq_trace_sq hA]
  conv_lhs => rw [hermitian_eq_sum_projMatrix hA]
  rw [Finset.sum_mul, Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Matrix.trace_sum, map_sum]
  have hterm : ∀ k : Fin d,
      RCLike.re ((((hA.eigenvalues j : 𝕜) • projMatrix (hA.eigenvectorBasis j)) *
        ((hA.eigenvalues k : 𝕜) • projMatrix (hA.eigenvectorBasis k))).trace) =
      if j = k then (hA.eigenvalues j) ^ 2 else 0 := by
    intro k
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, trace_projMatrix_mul]
    simp only [smul_eq_mul, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    unfold sqOverlap
    by_cases hjk : j = k
    · subst hjk
      rw [orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal]
      simp [sq]
    · rw [orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal]
      simp [hjk]
  simp_rw [hterm]
  simp

lemma hermitian_eigenvalues_nonneg_of_psd {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian)
    (hpsd : ∀ v : EuclideanSpace 𝕜 (Fin d), 0 ≤ RCLike.re (quadForm A v)) (j : Fin d) :
    0 ≤ hA.eigenvalues j := by
  have h := hpsd (hA.eigenvectorBasis j)
  rw [hermitian_quadForm_re hA] at h
  have hterm : ∀ k : Fin d,
      hA.eigenvalues k * sqOverlap (hA.eigenvectorBasis k) (hA.eigenvectorBasis j) =
      if k = j then hA.eigenvalues j else 0 := by
    intro k
    unfold sqOverlap
    by_cases hkj : k = j
    · subst hkj
      rw [orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal]
      simp
    · rw [orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal]
      simp [hkj]
  simp_rw [hterm] at h
  simpa using h

lemma hermitian_abs_quadForm_le_sqrt_frobSq {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) {v : EuclideanSpace 𝕜 (Fin d)}
    (hv : ‖v‖ = 1) :
    |RCLike.re (quadForm A v)| ≤ Real.sqrt (frobSq A) := by
  rw [hermitian_quadForm_re hA]
  have hsum_sq : ∑ j : Fin d, sqOverlap (hA.eigenvectorBasis j) v = 1 := by
    have := hA.eigenvectorBasis.sum_sq_norm_inner_right v
    rw [hv] at this
    simpa [sqOverlap] using this
  have heig_le : ∀ j : Fin d, |hA.eigenvalues j| ≤ Real.sqrt (frobSq A) := by
    intro j
    have hsq : (hA.eigenvalues j) ^ 2 ≤ frobSq A := by
      rw [hermitian_frobSq_eq_sum_eigenvalues_sq hA]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (hA.eigenvalues k)) (Finset.mem_univ j)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  calc
    |∑ j : Fin d, hA.eigenvalues j * sqOverlap (hA.eigenvectorBasis j) v|
      ≤ ∑ j : Fin d, |hA.eigenvalues j * sqOverlap (hA.eigenvectorBasis j) v| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |hA.eigenvalues j| * sqOverlap (hA.eigenvectorBasis j) v := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (sqOverlap_nonneg _ _)]
    _ ≤ ∑ j : Fin d, Real.sqrt (frobSq A) * sqOverlap (hA.eigenvectorBasis j) v :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (heig_le j) (sqOverlap_nonneg _ _)
    _ = Real.sqrt (frobSq A) * ∑ j : Fin d, sqOverlap (hA.eigenvectorBasis j) v :=
        (Finset.mul_sum _ _ _).symm
    _ = Real.sqrt (frobSq A) := by rw [hsum_sq, mul_one]

/-! ### Centered frame operator and quadratic Welch bound -/

/-- Centered Frobenius identity `‖S - (N / d) I‖_F² = F_2(X) - N² / d`. -/
theorem frobSq_centered_frameOp {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ} (hd : 0 < d)
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} (hX : IsUnitConfig X) :
    frobSq (frameOp X - ((N : 𝕜) / (d : 𝕜)) • (1 : Matrix (Fin d) (Fin d) 𝕜)) =
      framePotential 2 X - (N : ℝ) ^ 2 / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set c : ℝ := (N : ℝ) / (d : ℝ)
  have hc_cast : ((N : 𝕜) / (d : 𝕜)) = (c : 𝕜) := by
    simp [c, map_div₀]
  have hH : (frameOp X - (c : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜)).IsHermitian := by
    refine (frameOp_isHermitian X).sub ?_
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, RCLike.star_def, RCLike.conj_ofReal]
    · have hba : b ≠ a := Ne.symm hab
      simp [Matrix.conjTranspose_apply, hab, hba]
  rw [hc_cast, frobSq_hermitian_eq_trace_sq hH]
  have hexp :
      (frameOp X - (c : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜)) *
      (frameOp X - (c : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜)) =
      frameOp X * frameOp X - (2 * c : 𝕜) • frameOp X + (c ^ 2 : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    trace_frameOp hX, Matrix.trace_one, Fintype.card_fin]
  simp only [map_add, map_sub, smul_eq_mul, trace_frameOp_sq_re X]
  have h1 : RCLike.re ((2 * c : 𝕜) * (N : 𝕜)) = 2 * c * (N : ℝ) := by
    have : (2 * c : 𝕜) * (N : 𝕜) = (((2 * c * (N : ℝ) : ℝ) : 𝕜)) := by push_cast; ring
    rw [this, RCLike.ofReal_re]
  have h2 : RCLike.re ((c ^ 2 : 𝕜) * (d : 𝕜)) = c ^ 2 * (d : ℝ) := by
    have : (c ^ 2 : 𝕜) * (d : 𝕜) = (((c ^ 2 * (d : ℝ) : ℝ) : 𝕜)) := by push_cast; ring
    rw [this, RCLike.ofReal_re]
  rw [h1, h2]
  dsimp only [c]
  field_simp [hdR.ne']
  ring

/-- Quadratic Welch bound: `N² / d ≤ F_2(X)` for every `N`-point unit configuration in `𝔽^d`. -/
theorem welch_bound {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ} (hd : 0 < d)
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} (hX : IsUnitConfig X) :
    (N : ℝ) ^ 2 / (d : ℝ) ≤ framePotential 2 X := by
  have h := frobSq_nonneg (frameOp X - ((N : 𝕜) / (d : 𝕜)) • (1 : Matrix (Fin d) (Fin d) 𝕜))
  rw [frobSq_centered_frameOp hd hX] at h
  linarith

/-! ### Projector-Frobenius distance and triangle inequality for `√(1 - s(x, y))` -/

lemma frobSq_projMatrix_sub {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {x y : EuclideanSpace 𝕜 (Fin d)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    frobSq (projMatrix x - projMatrix y) = 2 * (1 - sqOverlap x y) := by
  have hH : (projMatrix x - projMatrix y).IsHermitian :=
    (projMatrix_isHermitian x).sub (projMatrix_isHermitian y)
  rw [frobSq_hermitian_eq_trace_sq hH]
  have hexp : (projMatrix x - projMatrix y) * (projMatrix x - projMatrix y) =
      projMatrix x * projMatrix x - projMatrix x * projMatrix y -
      projMatrix y * projMatrix x + projMatrix y * projMatrix y := by
    rw [sub_mul, mul_sub, mul_sub]; abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, trace_projMatrix_mul,
    trace_projMatrix_mul, trace_projMatrix_mul, trace_projMatrix_mul, sqOverlap_self hx,
    sqOverlap_self hy, sqOverlap_comm y x]
  simp only [map_add, map_sub, RCLike.ofReal_re, RCLike.ofReal_one, RCLike.one_re]
  ring

/-- Triangle inequality for the projective sine distance `√(1 - s(x, y))`. -/
lemma sqrt_one_sub_sqOverlap_triangle {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {x a y : EuclideanSpace 𝕜 (Fin d)} (hx : ‖x‖ = 1) (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) :
    Real.sqrt (1 - sqOverlap x y) ≤
      Real.sqrt (1 - sqOverlap x a) + Real.sqrt (1 - sqOverlap a y) := by
  have htri := sqrt_frobSq_add_le (projMatrix x - projMatrix a) (projMatrix a - projMatrix y)
  have hadd : (projMatrix x - projMatrix a) + (projMatrix a - projMatrix y) =
      projMatrix x - projMatrix y := by abel
  rw [hadd, frobSq_projMatrix_sub hx hy, frobSq_projMatrix_sub hx ha,
    frobSq_projMatrix_sub ha hy] at htri
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_add] at htri
  exact le_of_mul_le_mul_left htri h2

/-! ### Off-diagonal quadratic-form bounds for pairwise-low anchors -/

/-- Lower bound on `‖∑ i, c_i a_i‖²` for unit vectors `a : Fin m → E` with pairwise overlaps
`‖⟪a_i, a_j⟫‖ ≤ ζ` (`i ≠ j`): `(1 - (m - 1) ζ) ∑ i, ‖c_i‖² ≤ ‖∑ i, c_i a_i‖²`. -/
lemma norm_linear_comb_sq_ge_of_pairwise_low {𝕜 : Type*} [RCLike 𝕜] {d m : ℕ}
    {a : Fin m → EuclideanSpace 𝕜 (Fin d)} (ha : ∀ i, ‖a i‖ = 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hlow : ∀ i j : Fin m, i ≠ j → sqOverlap (a i) (a j) ≤ ζ ^ 2)
    (c : Fin m → 𝕜) :
    (1 - ((m - 1 : ℕ) : ℝ) * ζ) * (∑ i : Fin m, ‖c i‖ ^ 2) ≤
      ‖∑ i : Fin m, c i • a i‖ ^ 2 := by
  have hpair : ∀ i j : Fin m, i ≠ j → ‖@inner 𝕜 _ _ (a i) (a j)‖ ≤ ζ := by
    intro i j hij
    have hsq := hlow i j hij
    unfold sqOverlap at hsq
    nlinarith [norm_nonneg (@inner 𝕜 _ _ (a i) (a j))]
  have hnorm_sq :
      ‖∑ i : Fin m, c i • a i‖ ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, RCLike.re (star (c i) * c j * @inner 𝕜 _ _ (a i) (a j)) := by
    rw [← @inner_self_eq_norm_sq 𝕜, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, mul_assoc]
    rfl
  rw [hnorm_sq]
  have hdiag : ∀ i : Fin m,
      RCLike.re (star (c i) * c i * @inner 𝕜 _ _ (a i) (a i)) = ‖c i‖ ^ 2 := by
    intro i
    rw [inner_self_eq_norm_sq_to_K, ha i]
    simp only [one_pow, RCLike.ofReal_one, mul_one]
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hoff : ∀ i j : Fin m, i ≠ j →
      -(ζ / 2 * (‖c i‖ ^ 2 + ‖c j‖ ^ 2)) ≤
        RCLike.re (star (c i) * c j * @inner 𝕜 _ _ (a i) (a j)) := by
    intro i j hij
    have h1 : |RCLike.re (star (c i) * c j * @inner 𝕜 _ _ (a i) (a j))| ≤
        ‖star (c i) * c j * @inner 𝕜 _ _ (a i) (a j)‖ := RCLike.abs_re_le_norm _
    have h2 : ‖star (c i) * c j * @inner 𝕜 _ _ (a i) (a j)‖ ≤ ζ * (‖c i‖ * ‖c j‖) := by
      rw [norm_mul, norm_mul, RCLike.star_def, RCLike.norm_conj]
      calc
        ‖c i‖ * ‖c j‖ * ‖@inner 𝕜 _ _ (a i) (a j)‖ ≤ ‖c i‖ * ‖c j‖ * ζ :=
          mul_le_mul_of_nonneg_left (hpair i j hij) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ζ * (‖c i‖ * ‖c j‖) := by ring
    have h3 : ‖c i‖ * ‖c j‖ ≤ (‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖c i‖ - ‖c j‖)]
    have h4 : |RCLike.re (star (c i) * c j * @inner 𝕜 _ _ (a i) (a j))| ≤
        ζ / 2 * (‖c i‖ ^ 2 + ‖c j‖ ^ 2) := by
      nlinarith
    exact (abs_le.mp h4).1
  have hsplit : ∀ i : Fin m,
      (∑ j : Fin m, RCLike.re (star (c i) * c j * @inner 𝕜 _ _ (a i) (a j))) ≥
      ‖c i‖ ^ 2 - ∑ j ∈ Finset.univ.erase i, (ζ / 2 * (‖c i‖ ^ 2 + ‖c j‖ ^ 2)) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
    have hsum_ge : -(∑ j ∈ Finset.univ.erase i, (ζ / 2 * (‖c i‖ ^ 2 + ‖c j‖ ^ 2))) ≤
        ∑ j ∈ Finset.univ.erase i, RCLike.re (star (c i) * c j * @inner 𝕜 _ _ (a i) (a j)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
    linarith
  have htot :
      ∑ i : Fin m, (‖c i‖ ^ 2 - ∑ j ∈ Finset.univ.erase i, (ζ / 2 * (‖c i‖ ^ 2 + ‖c j‖ ^ 2))) ≤
      ∑ i : Fin m, ∑ j : Fin m, RCLike.re (star (c i) * c j * @inner 𝕜 _ _ (a i) (a j)) :=
    Finset.sum_le_sum fun i _ ↦ hsplit i
  have hsum_off :
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (ζ / 2 * (‖c i‖ ^ 2 + ‖c j‖ ^ 2)) =
      ((m - 1 : ℕ) : ℝ) * ζ * ∑ i : Fin m, ‖c i‖ ^ 2 := by
    have h1 : ∀ i : Fin m,
        ∑ j ∈ Finset.univ.erase i, (ζ / 2 * (‖c i‖ ^ 2 + ‖c j‖ ^ 2)) =
        ζ / 2 * (((m - 1 : ℕ) : ℝ) * ‖c i‖ ^ 2 + ((∑ j : Fin m, ‖c j‖ ^ 2) - ‖c i‖ ^ 2)) := by
      intro i
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm, Nat.cast_one]
      rw [hcast]
      ring
  rw [Finset.sum_sub_distrib, hsum_off] at htot
  linarith

/-- Any family of unit vectors in `𝔽^d` with pairwise overlaps `≤ ζ²` (`(m - 1) ζ < 1`) is
linearly independent, and hence has cardinality `m ≤ d`. -/
lemma linearIndependent_of_pairwise_low {𝕜 : Type*} [RCLike 𝕜] {d m : ℕ}
    {a : Fin m → EuclideanSpace 𝕜 (Fin d)} (ha : ∀ i, ‖a i‖ = 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hsmall : ((m - 1 : ℕ) : ℝ) * ζ < 1)
    (hlow : ∀ i j : Fin m, i ≠ j → sqOverlap (a i) (a j) ≤ ζ ^ 2) :
    LinearIndependent 𝕜 a := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hlb := norm_linear_comb_sq_ge_of_pairwise_low ha hζ hlow c
  rw [hc, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hlb
  have hpos : 0 < 1 - ((m - 1 : ℕ) : ℝ) * ζ := sub_pos.mpr hsmall
  have hsum_le : ∑ i : Fin m, ‖c i‖ ^ 2 ≤ 0 := by nlinarith
  have hsum_eq : ∑ i : Fin m, ‖c i‖ ^ 2 = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _] at hsum_eq
  intro i
  have hi := hsum_eq i (Finset.mem_univ i)
  rw [sq_eq_zero_iff, norm_eq_zero] at hi
  exact hi

/-- If `a : Fin d → 𝔽^d` are `d` pairwise `ζ`-low unit vectors with `(d - 1) ζ < 1`, then every
unit vector `x ∈ 𝔽^d` satisfies `1 - (d - 1) ζ ≤ ∑ i, sqOverlap x (a i)`. -/
lemma sum_sqOverlap_anchors_ge {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (hd : 0 < d)
    {a : Fin d → EuclideanSpace 𝕜 (Fin d)} (ha : ∀ i, ‖a i‖ = 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hsmall : ((d - 1 : ℕ) : ℝ) * ζ < 1)
    (hlow : ∀ i j : Fin d, i ≠ j → sqOverlap (a i) (a j) ≤ ζ ^ 2)
    {x : EuclideanSpace 𝕜 (Fin d)} (hx : ‖x‖ = 1) :
    1 - ((d - 1 : ℕ) : ℝ) * ζ ≤ ∑ i : Fin d, sqOverlap x (a i) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hli : LinearIndependent 𝕜 a := linearIndependent_of_pairwise_low ha hζ hsmall hlow
  let B : Module.Basis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  let c : Fin d → 𝕜 := fun i ↦ B.repr x i
  have hx_eq : x = ∑ i : Fin d, c i • a i := by
    have h := (B.sum_repr x).symm
    simpa [B, c, coe_basisOfLinearIndependentOfCardEqFinrank] using h
  have hlb := norm_linear_comb_sq_ge_of_pairwise_low ha hζ hlow c
  rw [← hx_eq, hx, one_pow] at hlb
  have hcs : (1 : ℝ) ≤ (∑ i : Fin d, ‖c i‖ ^ 2) * (∑ i : Fin d, sqOverlap x (a i)) := by
    have h1 : (1 : ℝ) = RCLike.re (@inner 𝕜 _ _ x x) := by
      rw [inner_self_eq_norm_sq, hx, one_pow]
    have h2 : RCLike.re (@inner 𝕜 _ _ x (∑ i : Fin d, c i • a i)) ≤
        ∑ i : Fin d, ‖c i‖ * ‖@inner 𝕜 _ _ x (a i)‖ := by
      rw [inner_sum, map_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [inner_smul_right]
      calc
        RCLike.re (c i * @inner 𝕜 _ _ x (a i)) ≤ |RCLike.re (c i * @inner 𝕜 _ _ x (a i))| :=
          le_abs_self _
        _ ≤ ‖c i * @inner 𝕜 _ _ x (a i)‖ := RCLike.abs_re_le_norm _
        _ = ‖c i‖ * ‖@inner 𝕜 _ _ x (a i)‖ := norm_mul _ _
    rw [← hx_eq] at h2
    have h3 : (∑ i : Fin d, ‖c i‖ * ‖@inner 𝕜 _ _ x (a i)‖) ^ 2 ≤
        (∑ i : Fin d, ‖c i‖ ^ 2) * (∑ i : Fin d, ‖@inner 𝕜 _ _ x (a i)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖c i‖) (fun i ↦ ‖@inner 𝕜 _ _ x (a i)‖)
    have hsum_ge1 : (1 : ℝ) ≤ ∑ i : Fin d, ‖c i‖ * ‖@inner 𝕜 _ _ x (a i)‖ := by linarith
    have hsq1 : (1 : ℝ) ≤ (∑ i : Fin d, ‖c i‖ * ‖@inner 𝕜 _ _ x (a i)‖) ^ 2 := by nlinarith
    simpa [sqOverlap] using hsq1.trans h3
  have hpos_coeff : 0 < 1 - ((d - 1 : ℕ) : ℝ) * ζ := sub_pos.mpr hsmall
  have hsum_c_pos : 0 < ∑ i : Fin d, ‖c i‖ ^ 2 := by
    by_contra hle
    have hle' : ∑ i : Fin d, ‖c i‖ ^ 2 ≤ 0 := not_lt.mp hle
    have h0 : ∑ i : Fin d, ‖c i‖ ^ 2 = 0 :=
      le_antisymm hle' (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    rw [h0, zero_mul] at hcs
    linarith
  have hmul_le : (1 - ((d - 1 : ℕ) : ℝ) * ζ) * (∑ i : Fin d, ‖c i‖ ^ 2) ≤
      (∑ i : Fin d, ‖c i‖ ^ 2) * (∑ i : Fin d, sqOverlap x (a i)) :=
    hlb.trans hcs
  nlinarith

end TruthMines.Results.RepeatedFrameMinimizers

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith

/-!
# Projecting onto the column space of the defects

All calculations take place over the rationals. A matrix X of independent
columns gives the projection X (Xᵀ X)⁻¹ Xᵀ. Computing the trace on this
subspace will bound the number of columns in X.
-/

@[expose] public section

namespace TruthMines.Results.BookRamsey
open Matrix
variable {B R : Type*} [Fintype B] [Fintype R]

omit [Fintype B] in
theorem factor_columns (D : Matrix B B ℚ) (X : Matrix B R ℚ)
    (sp : Submodule.span ℚ (Set.range X.col) = Submodule.span ℚ (Set.range D.col)) :
    ∃ C : Matrix R B ℚ, D = X * C := by
  have e (j : B) : ∃ v, X.mulVec v = D.col j := by
    change D.col j ∈ LinearMap.range X.mulVecLin
    rw [Matrix.range_mulVecLin, sp]
    exact Submodule.subset_span (Set.mem_range_self j)
  choose c hc using e
  refine ⟨Matrix.of fun i j => c j i, ?_⟩
  ext i j
  exact (congrFun (hc j) i).symm

theorem projection (X : Matrix B R ℚ) (ind : LinearIndependent ℚ X.col) :
    ∃ P : Matrix B B ℚ, Pᵀ = P ∧ P * P = P ∧ P.trace = Fintype.card R ∧
      P * X = X ∧ ∃ C : Matrix R B ℚ, P = X * C := by
  classical
  have ix : LinearIndependent ℚ Xᵀ.row := ind
  have u : IsUnit (Xᵀ * X) := by
    rw [← Matrix.mulVec_surjective_iff_isUnit,
      Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.rank_transpose_mul_self,
      ← Matrix.rank_transpose X, ix.rank_matrix]
  have inv := Matrix.nonsing_inv_mul (Xᵀ * X) ((Matrix.isUnit_iff_isUnit_det _).mp u)
  have inv' := Matrix.mul_nonsing_inv (Xᵀ * X) ((Matrix.isUnit_iff_isUnit_det _).mp u)
  let P := X * (Xᵀ * X)⁻¹ * Xᵀ
  have px : P * X = X := by
    unfold P
    rw [Matrix.mul_assoc, Matrix.mul_assoc, inv, Matrix.mul_one]
  refine ⟨P, ?_, ?_, ?_, px, (Xᵀ * X)⁻¹ * Xᵀ, Matrix.mul_assoc ..⟩
  · simp [P, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  · change P * (X * _ * _) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, px]
  · unfold P
    rw [Matrix.trace_mul_cycle, inv', Matrix.trace_one]

private theorem trace_decrease (M P : Matrix B B ℚ)
    (ms : Mᵀ = M) (ps : Pᵀ = P) (pp : P * P = P) :
    (M * M * P).trace ≤ (M * M).trace := by
  let A := M - M * P
  have nn : 0 ≤ (A * Aᵀ).trace := by
    rw [Matrix.trace]
    apply Finset.sum_nonneg
    intro i _
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have sub : A * Aᵀ = M*M - M*P*M := by
    unfold A
    rw [transpose_sub, transpose_mul, ps, ms, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc M P P, pp]
    abel
  rw [sub, Matrix.trace_sub, Matrix.trace_mul_cycle M P M] at nn
  exact sub_nonneg.mp nn

/-- A trace bound and the energy on the selected columns when they are orthogonal. -/
theorem projection_bound (M D J : Matrix B B ℚ) (X : Matrix B R ℚ) (q L : ℚ)
    (hq : q ≠ 0) (ms : Mᵀ = M) (td : D.trace = 0)
    (dj : D * J = q • J) (ind : LinearIndependent ℚ X.col)
    (sp : Submodule.span ℚ (Set.range X.col) = Submodule.span ℚ (Set.range D.col))
    (eq : (M*M + (4 : ℚ) • D + q • J) * X = L • X) :
    L * Fintype.card R - q * J.trace ≤ (M*M).trace ∧
    (∀ [DecidableEq R], Xᵀ * X = q • (1 : Matrix R R ℚ) →
      ((M*X)ᵀ * (M*X)).trace = q * (L * Fintype.card R - q * J.trace)) := by
  obtain ⟨P, ps, pp, tp, px, C, pc⟩ := projection X ind
  obtain ⟨F, df⟩ := factor_columns D X sp
  have pd : P * D = D := by rw [df, ← Matrix.mul_assoc, px]
  have pj : P * J = J := by
    apply smul_right_injective _ hq
    change q • (P * J) = q • J
    rw [← Matrix.mul_smul, ← dj, ← Matrix.mul_assoc, pd]
  have e : (M*M + (4 : ℚ) • D + q • J) * P = L • P := by
    rw [pc, ← Matrix.mul_assoc, eq, Matrix.smul_mul]
  have tr : (M*M*P).trace = L * Fintype.card R - q * J.trace := by
    have t := congrArg Matrix.trace e
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add,
      trace_add, trace_smul, trace_smul, trace_smul, trace_mul_comm D P, trace_mul_comm J P,
      pd, pj, tp, td] at t
    simp only [smul_eq_mul] at t
    linarith
  refine ⟨tr ▸ trace_decrease M P ms ps pp, ?_⟩
  intro _ xx
  have xp : X * Xᵀ = q • P := by
    have a : X * Xᵀ * P = q • P := by
      rw [pc, ← Matrix.mul_assoc, Matrix.mul_assoc X Xᵀ, xx, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul]
    rw [Matrix.mul_assoc, ← ps, ← transpose_mul, px, ps] at a
    exact a
  rw [transpose_mul, ms, ← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ M M,
    trace_mul_cycle, ← Matrix.mul_assoc, xp, Matrix.smul_mul, Matrix.smul_mul, trace_smul, Matrix.mul_assoc,
    trace_mul_comm P, tr, smul_eq_mul]

end TruthMines.Results.BookRamsey

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import TruthMines.Results.RuskaiAudenaert.Statement

/-!
# Ranks and null spaces of positive matrices
-/

@[expose] public noncomputable section

namespace TruthMines.Results.RuskaiAudenaert

open Matrix Set Module
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder


variable {ι : Type*} [Fintype ι] {A B : Mat ι}

def null (X : Mat ι) := LinearMap.ker X.mulVecLin

theorem mem_null {x : ι → ℂ} : x ∈ null A ↔ A *ᵥ x = 0 := Iff.rfl

theorem rank_null (X : Mat ι) : X.rank + finrank ℂ (null X) = Fintype.card ι := by
  unfold Matrix.rank null
  rw [LinearMap.finrank_range_add_finrank_ker, finrank_pi]

theorem rank_of_null_le (h : null A ≤ null B) : B.rank ≤ A.rank := by
  have := Submodule.finrank_mono h
  have := rank_null A
  have := rank_null B
  omega

theorem null_eq (h : null A ≤ null B) (e : A.rank ≤ B.rank) : null A = null B := by
  apply Submodule.eq_of_le_of_finrank_le h
  have := rank_null A
  have := rank_null B
  omega

theorem null_add (ha : A.PosSemidef) (hb : B.PosSemidef) :
    null (A+B) = null A ⊓ null B := by
  ext x
  simp only [Submodule.mem_inf, mem_null]
  rw [← (ha.add hb).dotProduct_mulVec_zero_iff,
    ← ha.dotProduct_mulVec_zero_iff, ← hb.dotProduct_mulVec_zero_iff, add_mulVec, dotProduct_add]
  exact add_eq_zero_iff_of_nonneg (ha.dotProduct_mulVec_nonneg x) (hb.dotProduct_mulVec_nonneg x)

theorem null_scale {a : ℝ} (h : a ≠ 0) : null (a • A) = null A := by
  ext x
  simp only [mem_null, smul_mulVec, smul_eq_zero, h, false_or]

theorem null_segment {a b : ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (pa : 0 < a) (pb : 0 < b) :
    null (a • A + b • B) = null A ⊓ null B := by
  rw [null_add (ha.smul pa.le) (hb.smul pb.le), null_scale pa.ne', null_scale pb.ne']

theorem null_combination (A B : Mat ι) (a b : ℝ) :
    null A ⊓ null B ≤ null (a • A + b • B) := by
  intro x hx
  rw [mem_null, add_mulVec, smul_mulVec, smul_mulVec, mem_null.mp hx.1, mem_null.mp hx.2]
  simp

open Filter Topology
variable [DecidableEq ι]

theorem rank_persists (X : Mat ι) : ∀ᶠ Y in 𝓝 X, X.rank ≤ Y.rank := by
  obtain ⟨V, U, e, _, _, h⟩ := X.exists_rank_normal_form
  let i : Fin X.rank → ι := fun a => e.symm (Sum.inl a)
  let M := fun Y : Mat ι => (V * Y * U).submatrix i i
  have hc : Continuous (fun Y => (M Y).det) :=
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_submatrix
      i i).matrix_det
  have h1 : M X = 1 := by
    ext a b
    simp only [M, h, submatrix_apply, i, Equiv.apply_symm_apply, fromBlocks_apply₁₁]
  have hn : (M X).det ≠ 0 := by simp [h1]
  filter_upwards [hc.continuousAt.eventually_ne hn] with Y hy
  have er : (M Y).rank = X.rank := by rw [rank_of_det_ne_zero hy, Fintype.card_fin]
  exact er.ge.trans ((rank_submatrix_le _ i i).trans
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))

theorem closed_rank (r : ℕ) : IsClosed {X : Mat ι | X.rank ≤ r} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro X hx
  exact (rank_persists X).mono (fun _ hy h => hx (hy.trans h))

end TruthMines.Results.RuskaiAudenaert

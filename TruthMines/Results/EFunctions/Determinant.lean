module

public import TruthMines.Results.EFunctions.JetMatrix
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# An integral determinant with one small column

Replace a column by the linear combination of all columns, and rescale
the replacement before applying the determinant bound.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Finset Filter
open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers (integers integer_small)
open scoped Nat

variable {s : ℕ} {M : Matrix (Fin s) (Fin s) ℚ} {T H : ℝ}

theorem determinant_bound (hm : M.det ≠ 0) (hi : ∀ i j, M i j ∈ integers)
    (hb : ∀ i j, ‖M i j‖ ≤ H) (hT : 0 ≤ T) (y : Fin s → ℂ)
    (hy : ∀ i, T * ‖(∑ j, (M i j : ℂ) * y j)‖ ≤ H) (k : Fin s) :
    T * ‖y k‖ ≤ s ! * H^s := by
  let C := (Rat.castHom ℂ).mapMatrix M
  have hd : 1 ≤ ‖C.det‖ := by
    have hh : M.det ∈ integers := by
      rw [Matrix.det_apply']
      exact integers.sum_mem fun σ _ => integers.mul_mem (intCast_mem _ _)
        (integers.prod_mem fun i _ => hi _ _)
    rw [show C.det = (M.det : ℂ) from ((Rat.castHom ℂ).map_det M).symm,rat_norm]
    exact le_of_not_gt fun h => hm (integer_small hh h)
  let A := C.updateCol k ((T : ℂ) • C *ᵥ y)
  have he : ∀ i j, ‖A i j‖ ≤ H := by
    intro i j
    rw [show A = C.updateCol k ((T : ℂ) • C *ᵥ y) from rfl,updateCol_apply]
    split
    · rw [Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hT]
      exact hy i
    · exact (rat_norm (M i j)).le.trans (hb i j)
  have hn : ‖A.det‖ ≤ s ! * H^s := by
    have h := Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) he
    rw [Fintype.card_fin,nsmul_eq_mul] at h
    exact h
  rw [show A = C.updateCol k ((T : ℂ) • C *ᵥ y) from rfl,det_updateCol_smul,
    ← cramer_apply,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,
    one_mulVec,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hT,
    norm_mul] at hn
  exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) hd) hT).trans hn

variable {d : ℕ} {F : Fin d → Series} {p : Fin d → Poly} {u : Fin s → ℕ}
    (b : JetBasis F s)

theorem JetBasis.bound (hf : ∀ i, Arithmetic (F i))
    (hm : (b.matrix (testRow F p) u).det ≠ 0)
    {q : ℚ} (hq : q ≠ 0) (hT : 0 ≤ T)
    (hi : ∀ i j, q * b.form j (atOneJet (testRow F p) (u i)) ∈ integers ∧
      ‖q * b.form j (atOneJet (testRow F p) (u i))‖ ≤ H)
    (hy : ∀ i, T * (‖q‖ * ‖atOneJet (testRow F p) (u i)‖) ≤ H) (k : Fin s) :
    T * ‖b.vector k‖ ≤ s ! * H^s := by
  refine determinant_bound (M := q • b.matrix (testRow F p) u) ?_
    (fun i j => (hi i j).1) (fun i j => (hi i j).2) hT b.vector ?_ k
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hq) hm
  intro i
  have hh : atOneJet (testRow F p) (u i) ∈ Submodule.span ℚ (Set.range b.vector) :=
    values_span hf b.spans p (u i)
  simp only [Matrix.smul_apply,smul_eq_mul,JetBasis.matrix,of_apply,Rat.cast_mul,
    mul_assoc,← mul_sum,b.expand hh,norm_mul,rat_norm]
  exact hy i

lemma height_gap {x : ℂ} (hx : x ≠ 0) {N R : ℕ} (h : N*s < R) :
    ∀ᶠ t : ℕ in atTop, (s ! : ℝ) * ((t : ℝ)^(N*t))^s < (t : ℝ)^(R*t) * ‖x‖ := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (s ! / ‖x‖))] with t ht ht'
  have ht1 : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hy : (s ! : ℝ) < t * ‖x‖ := (div_lt_iff₀ (norm_pos_iff.mpr hx)).mp ht'
  rw [← pow_mul]
  refine (mul_lt_mul_of_pos_right hy (by positivity : 0 < (t : ℝ)^(N*t*s))).trans_le ?_
  rw [mul_right_comm _ ‖x‖,← pow_succ']
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_right₀ ht1
  have he := Nat.mul_le_mul_right t h
  rw [Nat.succ_mul, mul_right_comm N] at he
  omega

end TruthMines.EFunctions

module

public import TruthMines.AdderRenyi.Marks

/-!
# A reciprocal geometric mean bound for the input law
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderRenyi

open Finset Function Real
open scoped Classical

open Sandglass

variable {I : Type} [Fintype I] [DecidableEq I]
  (p : Law (I → Bool)) {ε : ℝ}

private theorem normalize_score (he : 0 < ε) (s : I → Fin 3) (m : I → Bool) :
    p.mean (checkBits univ s m) * (score p ε univ s m)⁻¹ ≤ 1 + ε := by
  rw [← div_eq_mul_inv, div_le_iff₀ (score_pos p he _ _ _), score]
  have h : 1 + ε ≠ 0 := by positivity
  rw [mul_left_comm, mul_inv_cancel₀ h, mul_one]
  exact le_add_of_nonneg_left he.le

/-- Only one input law appears in the geometric mean. The other input may
be fixed arbitrarily. -/
theorem cancel_bound (he : 0 < ε) (v : Tilt) (y : I → Bool) :
    p.mean (fun x ↦ (∏ i, v.ratio (output x y i)) *
      exp (-logScore p v ε (output x y))) ≤ 1 + ε := by
  have h (x : I → Bool) := mul_le_mul_of_nonneg_left
    (reciprocal (iid I v.retain) (score p ε univ (output x y)) (score_pos p he _ _))
    (prod_nonneg (s := univ) (fun i _ ↦ v.ratio_nonneg (output x y i)))
  simp only [change_mask] at h
  refine (p.mono (fun x _ ↦ h x)).trans ?_
  rw [mean_comm]
  apply Law.mean_le
  intro m _
  rw [p.rmul]
  exact normalize_score p he _ _

end TruthMines.AdderRenyi

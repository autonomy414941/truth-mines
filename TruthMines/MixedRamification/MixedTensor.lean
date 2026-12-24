module

public import TruthMines.MixedRamification.Factors
public import Mathlib.Tactic.Linarith

/-!
# Uniform Kuga–Satake comparison on the two ramified systems

The maps are rational for every positive integral scale. The
normalization on the positive plane uses only the positive real square
root of the ratio of the polarizations.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS

theorem Factors.transport {A : Sq 6} {m s k l : ℤ}
    (h : Factors A s k l) (hm : 0 < m) {v w : Six}
    (hv : form ℚ (m • A) v ≠ 0) (hw : form ℚ partner w ≠ 0) :
    Compares (form ℚ (m • A)) (form ℚ partner) sqrtFive (direct m s k) 5 v w := by
  apply (h.forward m).compares (h.backward hm)
    (fun x => (h.inverse hm x).1) (fun x => (h.inverse hm x).2) _ hv hw
  refine ⟨_, _, direct_expansion m s k, fun t ht => ?_⟩
  push_cast at ht ⊢
  have hk : (0 : ℝ) < k := by exact_mod_cast h.pos
  have hs : (3 : ℝ) ≤ s := by exact_mod_cast h.large
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
  exact mul_pos (div_pos hp hk) (by nlinarith)

def auxiliary : Six := ![1,0,0,0,0,0]

theorem auxiliary_source : form ℚ source auxiliary = -6 := by
  norm_num [form_apply, auxiliary, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    scalar_apply, source, Entries.read]

theorem auxiliary_twist : form ℚ twist auxiliary = -12 := by
  norm_num [form_apply, auxiliary, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    scalar_apply, twist, Entries.read]

theorem auxiliary_partner : form ℚ partner auxiliary = -18 := by
  norm_num [form_apply, auxiliary, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    scalar_apply, partner, Entries.read]

theorem mixed_ks {m : ℤ} (hm : 0 < m) :
    Compares (form ℚ (m • source)) (form ℚ partner) sqrtFive
      (direct m 4 11) 5 auxiliary auxiliary ∧
    Compares (form ℚ (m • twist)) (form ℚ partner) sqrtFive
      (direct m 15 22) 5 auxiliary auxiliary := by
  have hw : form ℚ partner auxiliary ≠ 0 := by rw [auxiliary_partner]; norm_num
  refine ⟨factors_source.transport hm ?_ hw, factors_twist.transport hm ?_ hw⟩
  · rw [form_scale, auxiliary_source]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hm.ne') (by norm_num)
  · rw [form_scale, auxiliary_twist]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hm.ne') (by norm_num)

end

end TruthMines.MixedRamification

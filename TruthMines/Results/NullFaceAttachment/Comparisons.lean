module

public import TruthMines.Results.NullFaceAttachment.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Derivation of all the uniform chart comparisons -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart Optical
attribute [local instance] Chart.formSpace Chart.formGroup

namespace Crossing

variable {g : Optical} {Y : Chart} {m : Event → Form} (d : Crossing g Y m) {p : Event}
include d

/-- All the uniform inequalities required by the energy argument
hold with a common constant, before any rescaling. -/
lemma comparisons :
    ∃ K : ℝ, 1 ≤ K ∧ (∀ p ∈ Y.source, UniformAt g Y K p) ∧
      ∀ y ∈ ball (0:Event) 1, ∀ V, ‖V‖ ≤ K * ‖m y V‖ := by
  obtain ⟨L,hL,hd⟩ := d.det_control
  let K := max L (3*d.C)
  have hc := d.pos
  have h1 : L ≤ K := le_max_left _ _
  have h2 : 3*d.C ≤ K := le_max_right _ _
  have h3 : d.C ≤ K := by linarith only [hc,h2]
  have h4 : 2*d.C ≤ K := by linarith only [hc,h2]
  refine ⟨K,hL.trans h1,?_,fun y hy V => (d.tgt.lower hc hy V).trans
    (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))⟩
  intro p hp
  have hy := d.guard hp
  refine ⟨(one_div_le_one_div_of_le (zero_lt_one.trans_le hL) h1).trans (hd _ hp).1,
    (hd _ hp).2.trans h1,?_,d.vertical_neg hp,d.upos hp,d.vpos hp,d.hit.future _ hp,
    d.timeL hp,?_,?_,fun Z h => (d.observer hp Z h).trans
      (mul_le_mul_of_nonneg_right h4 (abs_nonneg _))⟩
  · intro Z W
    rw [d.hit.isometry _ hp]
    exact (eval_le _ _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((d.tgt.major hc hy).trans h2) (norm_nonneg _)) (norm_nonneg _))
  · intro Z h
    have hm := d.tgt.spatial _ hy (J Y p Z)
    rw [← d.hit.isometry _ hp,show (J Y p Z).1 = 0 from h,
      zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right h3
      (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hm) hc))
  · intro Z h
    have hm := d.tgt.spatial _ hy (J Y p Z)
    rw [← d.hit.isometry _ hp,h,mul_zero,zero_add] at hm
    have ha : ‖J Y p Z‖ ≤ d.C * |dt Y p Z| := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_abs]; exact hm
    exact ha.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))

end Crossing

end TruthMines.Results.NullFaceAttachment

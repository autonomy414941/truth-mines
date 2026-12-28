module

public import TruthMines.Results.FiveBody.SlabScale

/-!
# Savings in each angular regime at the unit slab
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

namespace Slab

variable {F k r D w l : ℝ} (h : Slab F k r D w l)
include h

lemma narrow_loss (hl : l ≤ F/k^1500) :
    r^24 * loss F r w l * k^500 ≤ F^2 := by
  have hk := h.large.kpos
  have hf := h.large.pos
  have hr := h.pos
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.loss_bound (by positivity)) (by positivity)) ?_
  unfold tolerance
  rcases max_choice l (F/r^20) with he|he
  · rw [he]
    calc
      _ ≤ r^24 * (F/k^1500)^2 * k^500 := by have := h.spin; gcongr
      _ = F^2 * (r^24*k^500 / k^3000) := by field_simp
      _ ≤ F^2 := by
        apply mul_le_of_le_one_right (sq_nonneg _)
        rw [div_le_one (by positivity)]
        exact le_trans (mul_le_mul_of_nonneg_right (h.powered_high 24) (by positivity))
          ((pow_add k (101*24) 500).symm.le.trans (h.large.power (by decide)))
  · rw [he,show r^24 * (F/r^20)^2 * k^500 = F^2 * (k^500/r^16) by field_simp]
    exact mul_le_of_le_one_right (sq_nonneg _)
      ((div_le_one (by positivity)).mpr ((h.large.power (by decide)).trans (h.powered_low 16)))

lemma aimed_loss : r^24 * loss F r w l * k^500 ≤ 2^4 * F^4 := by
  have hk := h.large.kpos
  have hf := h.large.pos
  have hr := h.pos
  have ht := h.tpos
  have he := h.denom
  have hu : 0 ≤ loss F r w l := by
    have := h.wpos
    have := h.spin
    unfold loss
    positivity
  rcases h.narrow with hw|hl
  · have hb : (k^1500/4)^2 * loss F r w l ≤ F^4 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw 2) hu).trans h.normalized
    have hh : r^24*k^500 ≤ k^3000 :=
      le_trans (mul_le_mul_of_nonneg_right (h.powered_high 24) (by positivity))
        ((pow_add k (101*24) 500).symm.le.trans (h.large.power (by decide)))
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hh hu).trans (by
      rw [div_pow,← pow_mul] at hb
      linarith only [hb])
  · apply (h.narrow_loss hl).trans
    exact (pow_le_pow_right₀ h.large.one (by decide : 2 ≤ 4)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))

lemma low_speed (hw : w ≤ k^2) : l ≤ F/k^1500 := by
  have hk := h.large.kpos
  have hh : 4 < k^1498 := by
    have ht : (2:ℝ)^3 ≤ k^3 := pow_le_pow_left₀ (by norm_num) h.large.two _
    exact (show (4:ℝ) < 2^3 by norm_num).trans_le (ht.trans (h.large.power (by decide)))
  have he : k^2 < k^1500/4 := by
    rw [lt_div_iff₀ (by norm_num),show k^1500 = k^2*k^1498 from pow_add k 2 1498]
    exact mul_lt_mul_of_pos_left hh (by positivity)
  exact h.narrow.resolve_left (hw.trans_lt he).not_ge

lemma bounded_loss (hw : w ≤ k^2) : r^20 * (w^2 * loss F r w l) * k^496 ≤ F^2 := by
  have hk := h.large.kpos
  have hf := h.large.pos
  have hr := h.pos
  have hw' := h.wpos
  have hs := h.spin
  have hu : 0 ≤ loss F r w l := by unfold loss; positivity
  refine le_trans ?_ (h.narrow_loss (h.low_speed hw))
  calc
    _ ≤ r^24 * ((k^2)^2 * loss F r w l) * k^496 := by have := h.one; gcongr; decide
    _ = _ := by ring

end Slab

end PhaseChange
end TruthMines.FiveBody

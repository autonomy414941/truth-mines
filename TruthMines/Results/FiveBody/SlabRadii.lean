module

public import TruthMines.Results.FiveBody.SlabPowers

/-!
# All the radii of the unit-slab cells fit in the finite dyadic grid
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

lemma momentum_range : InRange k (F*r^20) :=
  h.large.times (by decide) h.vel (h.powered_high _)

lemma binary_range : InRange k (F/(r^20)^2) ∧ InRange k (F/r^20) := by
  constructor
  · rw [← pow_mul]
    exact h.large.ratio (by decide) (one_le_pow₀ h.one) (h.powered_high _)
  · exact h.large.ratio (by decide) h.vel (h.powered_high _)

lemma length_range : InRange k D := by
  have hh := h.length
  rw [← pow_mul] at hh
  exact h.large.between (by decide) (by decide : 1 ≤ 10000) hh (h.size.trans (h.large.at_least le_rfl))

lemma spin_range : InRange k (tolerance F r l) :=
  ⟨h.binary_range.2.1.trans (le_max_right _ _),h.twide.trans (h.large.power (by decide))⟩

lemma high_speed : F*r^20 ≤ k^(101*20+1) :=
  (mul_le_mul_of_nonneg_left (h.powered_high 20) h.large.pos.le).trans h.large.scaled

lemma angular_range {B : ℝ} (hb : B = F*r^19 ∨ B = (F*r^20)^2) :
    (angularShell F r D w l B).Bounded k := by
  have hf := h.large.one
  have hv := h.vel
  refine ⟨h.momentum_range,h.momentum_range,h.momentum_range,h.binary_range.1,
    h.binary_range.2,h.length_range,h.large.simple (by decide) h.speed
      (h.limit.trans h.high_speed),h.spin_range,?_,h.large.const_range⟩
  rcases hb with rfl|rfl
  · exact h.large.times (by decide) (one_le_pow₀ h.one) (h.powered_high _)
  · have hh := one_le_mul_of_one_le_of_one_le hf hv
    exact h.large.simple (by decide : (101*20+1)*2 ≤ 10000) (one_le_pow₀ hh)
      (by rw [pow_mul]; exact pow_le_pow_left₀ (zero_le_one.trans hh) h.high_speed _)

lemma tube_range {Q : ℝ} (hl : 1 ≤ Q) (hu : Q ≤ F*r^20) (hw : 2 ≤ w) :
    (tubeShell F r D w l Q).Bounded k := by
  have hh := h.large.simple (by decide) hl (hu.trans h.high_speed)
  have he : w-1 ≤ k^(101*20+1) := (sub_le_self w zero_le_one).trans (h.limit.trans h.high_speed)
  refine ⟨h.momentum_range,hh,h.momentum_range,h.binary_range.1,h.binary_range.2,
    h.length_range,h.large.simple (by decide) (by change 1 ≤ w-1; linarith) he,h.spin_range,h.large.const_range,?_⟩
  have hp := one_le_mul_of_one_le_of_one_le h.large.one (one_le_pow₀ (n := 22) h.one)
  change InRange k (F*r^22/Q)
  refine h.large.between (by decide : 101*20+1 ≤ 10000) (by decide : 101*22+1 ≤ 10000) ?_ ?_
  · have hq : 0 < Q := by linarith
    have := hu.trans h.high_speed
    gcongr
  · exact (div_le_self (zero_le_one.trans hp) hl).trans
      ((mul_le_mul_of_nonneg_left (h.powered_high 22) h.large.pos.le).trans h.large.scaled)

end Slab

end PhaseChange
end TruthMines.FiveBody

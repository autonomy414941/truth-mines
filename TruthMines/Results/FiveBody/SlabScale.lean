module

public import TruthMines.Results.FiveBody.PowerScale

/-!
# Scalar parameters on the incoming unit slab

Here V is r²⁰, w is one plus the messenger momentum norm, and l is
the triple spin norm. The effective spin tolerance includes F/V.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

structure Slab (F k r D w l : ℝ) : Prop where
  large : Large F k
  lower : k^39 ≤ r
  upper : r ≤ k^101
  length : 1/(k^2000)^2 ≤ D
  size : D ≤ F
  speed : 1 ≤ w
  limit : w ≤ F*r^20
  spin : 0 ≤ l
  wide : l ≤ k^7
  narrow : k^1500/4 ≤ w ∨ l ≤ F/k^1500

def tolerance (F r l : ℝ) := max l (F/r^20)
def slabRate (F w l : ℝ) := F*w/(1+w*l)^3
def loss (F r w l : ℝ) := (tolerance F r l)^2/(1+w*l)^3

namespace Slab

variable {F k r D w l : ℝ} (h : Slab F k r D w l)
include h

lemma one : 1 ≤ r := (one_le_pow₀ h.large.base).trans h.lower
lemma pos : 0 < r := zero_lt_one.trans_le h.one
lemma vel : 1 ≤ r^20 := one_le_pow₀ h.one
lemma wpos : 0 < w := zero_lt_one.trans_le h.speed
lemma dpos : 0 < D := by
  have := h.large.kpos
  exact lt_of_lt_of_le (by positivity) h.length

lemma powered_low (a : ℕ) : k^(39*a) ≤ r^a := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg h.large.kpos.le _) h.lower _

lemma powered_high (a : ℕ) : r^a ≤ k^(101*a) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ h.pos.le h.upper _

lemma tpos : 0 < tolerance F r l :=
  (div_pos h.large.pos (pow_pos h.pos _)).trans_le (le_max_right _ _)

lemma twide : tolerance F r l ≤ k^7 := by
  refine max_le h.wide ((div_le_self h.large.pos.le h.vel).trans ?_)
  exact h.large.at_least (by decide)

lemma denom : 1 ≤ 1+w*l := le_add_of_nonneg_right (mul_nonneg h.wpos.le h.spin)

lemma loss_bound : loss F r w l ≤ (tolerance F r l)^2 :=
  div_le_self (sq_nonneg _) (one_le_pow₀ h.denom)

lemma normalized : w^2 * loss F r w l ≤ F^4 := by
  have hw := h.wpos
  have hr := h.pos
  have hf := h.large.pos
  have h₀ : 0 < 1+w*l := zero_lt_one.trans_le h.denom
  have hh : w*tolerance F r l ≤ F^2 * (1+w*l) := by
    rw [tolerance,mul_max_of_nonneg _ _ hw.le]
    refine max_le ((le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left h₀.le (one_le_pow₀ h.large.one))) ?_
    have hb := mul_le_mul_of_nonneg_right h.limit (show 0 ≤ F/r^20 by positivity)
    rw [show F*r^20*(F/r^20) = F^2 by field_simp] at hb
    exact hb.trans (le_mul_of_one_le_right (sq_nonneg _) h.denom)
  rw [loss,← mul_div_assoc,div_le_iff₀ (by positivity),← mul_pow]
  apply (pow_le_pow_left₀ (mul_nonneg hw.le h.tpos.le) hh 2).trans
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.denom (by decide)) (by positivity)

end Slab

end PhaseChange
end TruthMines.FiveBody

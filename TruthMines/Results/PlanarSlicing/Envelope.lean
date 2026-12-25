module

public import TruthMines.Results.PlanarSlicing.Obstacle

/-!
# Quadratic infimum and supremum envelopes

The double envelope stays between both transport constraints. The
constants in its regularity estimates are independent of the dual pair.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

namespace Obstacle

variable (b : Obstacle)

def lower (x : ℂ) := ⨅ y : ℂ, ‖x-y‖^2 + b.value y

def envelope (x : ℂ) := ⨆ z : ℂ, b.lower z - 2*‖x-z‖^2

lemma lower_le (x y : ℂ) : b.lower x ≤ ‖x-y‖^2 + b.value y := by
  apply ciInf_le
  exact ⟨0, forall_mem_range.mpr fun y => add_nonneg (sq_nonneg _) (b.nonneg _)⟩

lemma lower_nonneg (x : ℂ) : 0 ≤ b.lower x :=
  le_ciInf fun _ => add_nonneg (sq_nonneg _) (b.nonneg _)

lemma lower_bound (x : ℂ) : b.lower x ≤ 4 := by
  simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add] using (b.lower_le x x).trans (add_le_add le_rfl (b.bound x))

lemma le_envelope (x z : ℂ) : b.lower z - 2*‖x-z‖^2 ≤ b.envelope x := by
  refine le_ciSup (f := fun u => b.lower u - 2*‖x-u‖^2) ?_ z
  exact ⟨4, forall_mem_range.mpr fun z =>
    (sub_le_self _ (by positivity)).trans (b.lower_bound z)⟩

lemma lower_le_envelope (x : ℂ) : b.lower x ≤ b.envelope x := by
  simpa using b.le_envelope x x

lemma envelope_nonneg (x : ℂ) : 0 ≤ b.envelope x :=
  (b.lower_nonneg x).trans (b.lower_le_envelope x)

lemma envelope_le (x : ℂ) : b.envelope x ≤ b.value x := by
  apply ciSup_le
  intro z
  have H := b.lower_le z x
  rw [norm_sub_rev z x] at H
  linarith [sq_nonneg ‖x-z‖]

lemma envelope_bound (x : ℂ) : b.envelope x ≤ 4 :=
  (b.envelope_le x).trans (b.bound x)

lemma envelope_vanish (x : ℂ) (hx : 4 ≤ ‖x‖) : b.envelope x = 0 :=
  le_antisymm ((b.envelope_le x).trans (b.vanish x hx).le) (b.envelope_nonneg _)

lemma envelope_sub (x y : ℂ) : b.envelope x - b.envelope y ≤ 10*‖x-y‖ := by
  rw [sub_le_iff_le_add]
  apply ciSup_le
  intro z
  by_cases hd : 1 ≤ ‖x-y‖
  · linarith [b.lower_bound z, b.envelope_nonneg y, sq_nonneg ‖x-z‖]
  by_cases hz : 2 ≤ ‖x-z‖
  · nlinarith [b.lower_bound z, b.envelope_nonneg y, norm_nonneg (x-y)]
  have he : ‖y-z‖ - ‖x-z‖ ≤ ‖x-y‖ := by
    rw [norm_sub_rev x y]
    exact sub_le_iff_le_add.mpr (norm_sub_le_norm_sub_add_norm_sub ..)
  have ht : 2 * (‖y-z‖+‖x-z‖) ≤ 10 := by linarith
  have h := mul_le_mul he ht (by positivity) (norm_nonneg _)
  nlinarith only [h, b.le_envelope y z]

lemma envelope_lip (x y : ℂ) : |b.envelope x - b.envelope y| ≤ 10*‖x-y‖ := by
  have H := b.envelope_sub y x
  rw [norm_sub_rev y x] at H
  exact abs_le.mpr ⟨by linarith, b.envelope_sub x y⟩

lemma envelope_continuous : Continuous b.envelope := by
  apply LipschitzWith.continuous (K := 10)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using b.envelope_lip x y

end Obstacle

end TruthMines.Results.PlanarSlicing

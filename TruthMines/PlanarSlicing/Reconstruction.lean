module

public import TruthMines.PlanarSlicing.Kernel

/-!
# Uniform reconstruction of a regularized transport test
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PlanarSlicing

def errorCost := 4*invBudget + 10*mass

lemma errorCost_pos : 0 < errorCost := by
  have := mass_pos
  have := invBudget_nonneg
  unfold errorCost
  positivity

namespace Obstacle

variable (b : Obstacle) {s : ℝ}

lemma reconstruction (hs : 0 < s) (h1 : s ≤ 1) (x : Disk) :
    |potential (b.density s) x - mass * b.envelope x| ≤ 10*s*mass := by
  have hi := kernel_int hs h1
  have hj : Integrable (fun u => b.envelope ((x:ℂ)-u) * kernel s u) :=
    b.envelope_mul (X := fun u => (x:ℂ)-u) (by fun_prop) hi
  have he : s^2 * (potential (b.density s) x - mass * b.envelope x) =
      ∫ u, (b.envelope ((x:ℂ)-u) - b.envelope x) * kernel s u := by
    simp_rw [sub_mul]
    rw [integral_sub hj (hi.const_mul _), integral_const_mul, kernel_mass hs,
      mul_sub, b.potential_identity hs h1]
    ring
  apply le_of_mul_le_mul_left _ (by positivity : 0 < s^2)
  rw [← abs_of_pos (pow_pos hs 2), ← abs_mul, he, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul (10*s)) ?_).trans ?_
  · filter_upwards [volume.ae_ne (0:ℂ)] with u hu
    by_cases h : s ≤ ‖u‖
    · simp [kernel_vanish h]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg s hu)]
    apply mul_le_mul_of_nonneg_right _ (kernel_nonneg _ hu)
    have H := b.envelope_lip ((x:ℂ)-u) x
    rw [sub_right_comm, sub_self, zero_sub, norm_neg] at H
    exact H.trans (by linarith)
  rw [integral_const_mul, kernel_mass hs, abs_of_pos (pow_pos hs 2)]
  exact le_of_eq (by ring)

theorem representation (hs : 0 < s) (h1 : s ≤ 1) (x : Disk) :
    |regularized s (b.density s) x - mass * b.envelope x| ≤ s*errorCost := by
  have hi := approximation hs (b.density_bounded hs) x
  have hj := b.reconstruction hs h1 x
  exact (abs_sub_le _ _ _).trans ((add_le_add hi hj).trans (le_of_eq (by unfold errorCost; ring)))

end Obstacle

end TruthMines.PlanarSlicing

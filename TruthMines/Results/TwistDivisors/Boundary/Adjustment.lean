module

public import TruthMines.Results.TwistDivisors.Boundary.System
public import Mathlib.Analysis.Complex.Liouville

/-! # The regular logarithm is small, with a small derivative and Lipschitz constant -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary.System

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch LocalTheory Polar Metric
open scoped Classical
variable {L : ℕ} {h : ℝ} (A : System L h)

include A in
lemma kernel_cost :
    12 * Cross.cost * η L ≤ 1 / 10000 := by
  have h₀ := A.law.pos_cost
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (mul_nonneg zero_le_two h₀)) (η_nonneg L)) A.room.mixedCost

lemma adjustment_le (V : Profile) (i : Twist) {z : ℂ} (hz : lo ≤ z.re) :
    ‖A.adjustment V i z‖ ≤ 1 / 1000 * ℓ L i z.im := by
  have he := (probe_test Cross.kernel A.base A.pos A.width Cross.cost_pos.le i hz).est A.base V
  have hl := A.base.one i z.im
  have h₁ := mul_le_mul_of_nonneg_right A.kernel_cost (zero_le_one.trans hl)
  have h₂ := ℓ_lower A.base.weight i z.im
  rw [adjustment]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (A.small _ _ hz) (A.law.total_le (A.allowed V) i hz))) he).trans ?_)
  linarith [A.room.traceCost]

lemma adjustment_lip (V W : Profile) (i : Twist) {z : ℂ} (hz : lo ≤ z.re) :
    ‖A.adjustment V i z - A.adjustment W i z‖ ≤ dist V W / 1000 * ℓ L i z.im := by
  rw [adjustment, adjustment, add_sub_add_comm, add_sub_add_left_eq_sub]
  have hl := A.base.one i z.im
  have h₀ := η_nonneg L
  have hp := Cross.cost_pos
  have hs := A.law.pos_cost
  have hr := (probe_test Cross.kernel A.base A.pos A.width hp.le i hz).lip A.base V W
  have hf := A.law.total_lipschitz (A.allowed V) (A.allowed W)
    (by positivity : 0 ≤ 2 * η L * dist V W) (A.varies V W) i hz
  refine (norm_add_le _ _).trans ((add_le_add hf hr).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_right A.room.mixedCost
    (mul_nonneg (dist_nonneg (x := V) (y := W)) (zero_le_one.trans hl))
  have h₂ := le_mul_of_one_le_right
    (by positivity : 0 ≤ A.law.cost * (2 * η L * dist V W)) hl
  have h₃ : 0 ≤ dist V W * (6 * Cross.cost * ℓ L i z.im) * η L := by positivity
  linarith [mul_nonneg (dist_nonneg (x := V) (y := W)) (zero_le_one.trans hl)]

include A in
lemma strip {z : ℂ} (hz : |z.re| ≤ h) : lo < z.re := by
  unfold lo
  linarith [A.width, (abs_le.mp hz).1]

lemma adjustment_deriv (V : Profile) (i : Twist) {z : ℂ} (hz : |z.re| ≤ h) :
    ‖deriv (A.adjustment V i) z‖ ≤ 1 / 8 * ℓ L i z.im := by
  have hm (w : ℂ) (hw : w ∈ closedBall z (1 / 48)) : lo < w.re := by
    unfold lo
    have h₀ := (abs_re_le_norm _).trans (mem_closedBall_iff_norm.mp hw)
    rw [sub_re] at h₀
    linarith [A.width, (abs_le.mp hz).1, (abs_le.mp h₀).1]
  have hd : DifferentiableOn ℂ (A.adjustment V i) (closedBall z (1 / 48)) :=
    fun w hw => (A.adjustment_diff V i (hm w hw)).differentiableWithinAt
  have hh (w : ℂ) (hw : w ∈ sphere z (1 / 48)) :
      ‖A.adjustment V i w‖ ≤ 1 / 1000 * (2 * ℓ L i z.im) := by
    have hw' := sphere_subset_closedBall hw
    exact (A.adjustment_le V i (hm w hw').le).trans (mul_le_mul_of_nonneg_left
      (log_close A.base i (closedBall_subset_closedBall (by norm_num) hw')) (by norm_num))
  exact (norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : 0 < (1 / 48 : ℝ))
    (hd.diffContOnCl_ball Subset.rfl) hh).trans (by linarith [A.base.one i z.im])

end TruthMines.Results.TwistDivisors.Boundary.System

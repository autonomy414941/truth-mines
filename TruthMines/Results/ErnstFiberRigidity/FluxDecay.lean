module

public import TruthMines.Results.ErnstFiberRigidity.FlatSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.ErnstFiberRigidity

/-! # Weighted flux at an infinitely flat center

We estimate on a compact rectangle of ordinary (signed) radius and
angle. Only the solution and the lift discrepancy have to vanish to all
orders. No such estimate is assumed for their angular derivatives.
-/

open HorizontalDisk HorizontalDisk.Cylinder MeasureTheory
open scoped RealInnerProductSpace Interval

variable {D : Disk} {x : Base} {T C B τ t : ℝ}

lemma flux_norm (u v : DataSpace) (z : ℂ) (a : ℝ) :
    ‖⟪u, rot v⟫ + a * ‖u‖ ^ 2 + ‖z‖ ^ 2‖ ≤
      (‖u‖ + ‖z‖) * (‖v‖ + |a| * ‖u‖ + ‖z‖) := by
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  have hi := norm_inner_le_norm (𝕜 := ℝ) u (rot v)
  rw [rot_norm] at hi
  rw [norm_mul, Real.norm_eq_abs a, norm_of_nonneg (sq_nonneg _),
    norm_of_nonneg (sq_nonneg _)]
  nlinarith only [hi, mul_nonneg (norm_nonneg z) (norm_nonneg v),
    mul_nonneg (norm_nonneg z) (mul_nonneg (abs_nonneg a) (norm_nonneg u)),
    mul_nonneg (norm_nonneg u) (norm_nonneg z)]

lemma angle_bound (h : D.Smooth) (x : Base) (τ B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, exp t ≤ 1 → ∀ θ ∈ Icc 0 (2*π),
      ‖(D.cylinder x).flux rot τ B t θ‖ ≤
        (‖(D.cylinder x).u t θ‖ + ‖(D.cylinder x).z t θ‖) * C := by
  let v : Plane → DataSpace := fun y => D.u (D.polar x y.1 y.2)
  let z : Plane → ℂ := fun y => D.z (D.polar x y.1 y.2)
  have hv : ContDiff ℝ ∞ v := Disk.smooth_slice (h.u.comp h.smooth_polar) x
  have hz : ContDiff ℝ ∞ z := Disk.smooth_slice (h.z.comp h.smooth_polar) x
  let H : Plane → ℝ := fun y => ‖along ey v y‖ +
    |τ * (1-B*y.1) * D.coeffA x y| * ‖v y‖ + ‖z y‖
  have hc : Continuous H := by
    have h₁ := (Disk.smooth_along hv ey).continuous
    have h₂ := (h.smoothA x).continuous
    have h₃ := hv.continuous
    have h₄ := hz.continuous
    unfold H
    fun_prop
  obtain ⟨K,hk⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1) |>.prod
    (isCompact_Icc (a := 0) (b := 2*π))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|K|,abs_nonneg _,fun t ht θ hθ => ?_⟩
  unfold flux
  apply (flux_norm _ _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (D.cylinder x).uθ t θ = along ey v (exp t, θ) := Disk.logRad_dy hv t θ
  rw [he]
  exact (le_abs_self (H (exp t,θ))).trans
    ((hk (exp t,θ) ⟨⟨(exp_pos _).le,ht⟩,hθ⟩).trans (le_abs_self K))

lemma circle_order {E : Type} [NormedAddCommGroup E] {F : Plane → E} {n : ℕ}
    (D : Disk) (x : Base) (hf : Order n F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atBot, ∀ θ ∈ Icc 0 (2*π),
      ‖F (exp t • D.direction x θ)‖ ≤ C * exp t ^ n := by
  obtain ⟨B,hb,hh⟩ := hf
  have hd : Continuous (D.direction x) := by unfold Disk.direction Disk.cyc Disk.sn; fun_prop
  obtain ⟨K,hk⟩ := (isCompact_Icc (a := 0) (b := 2*π)).exists_bound_of_continuousOn
    hd.continuousOn
  obtain ⟨r, hr, he⟩ := Metric.mem_nhds_iff.mp hh
  have ht : Tendsto (fun t => exp t * |K|) atBot (𝓝 0) := by
    simpa using tendsto_exp_atBot.mul_const |K|
  refine ⟨B * |K| ^ n, by positivity, ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with t ht' θ hθ
  have hu : ‖exp t • D.direction x θ‖ ≤ exp t * |K| := by
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left ((hk θ hθ).trans (le_abs_self K)) (exp_pos _).le
  have ha : exp t • D.direction x θ ∈ Metric.ball (0:Plane) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hu.trans_lt ht'
  apply (he ha).trans
  rw [mul_assoc, mul_comm (|K|^n), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu n) hb

lemma mean_decay (h : D.Smooth) (hu : Flat (slice D.u x)) (hz : Flat (slice D.z x))
    (τ B : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ t in atBot, (D.cylinder x).meanFlux rot (2*π) τ B t ≤ C * exp t ^ n := by
  obtain ⟨K,hk,hh⟩ := angle_bound h x τ B
  obtain ⟨A,_,ha⟩ := circle_order D x (hu n)
  obtain ⟨L,_,hl⟩ := circle_order D x (hz n)
  refine ⟨(A+L)*K*|2*π-0|, ?_⟩
  filter_upwards [ha, hl, tendsto_exp_atBot.eventually (ge_mem_nhds zero_lt_one)] with t ht hs he
  have hm (θ) (hθ : θ ∈ Ι (0:ℝ) (2*π)) :
      ‖(D.cylinder x).flux rot τ B t θ‖ ≤ ((A+L)*exp t^n)*K := by
    rw [uIoc_of_le (by positivity)] at hθ
    have hi := Ioc_subset_Icc_self hθ
    apply (hh t he θ hi).trans
    rw [add_mul A L]
    exact mul_le_mul_of_nonneg_right (add_le_add (ht θ hi) (hs θ hi)) hk
  apply (le_abs_self _).trans
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hm).trans ?_
  exact le_of_eq (by ring)

end TruthMines.Results.ErnstFiberRigidity
end

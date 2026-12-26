/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpHorizonFlattening.Family
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace TruthMines.Results.SharpHorizonFlattening.Parameters
variable (p : Parameters)

/-- A small axial form on the equatorial belt spends only the strict
margin in the supersolution calculation. -/
public theorem rotating {b : ℝ} (hb : 0 < b) (hc : p.y b ^ 3 = 4)
    (ht : 1 + p.e < p.target b) :
    Real.pi * p.r 0 / arc p.h (-b) b ∈ rotatingRatios := by
  let m := p.sphere b hb hc ht
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), p.h 0 * p.r 0 ^ 3 * t ^ 2 < p.margin 0 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (continuous_const.mul (continuous_id.pow 2)).continuousAt.eventually_lt
      continuousAt_const (by simpa using p.margin_pos)
  obtain ⟨t, htp, hte⟩ := (Eventually.and (eventually_mem_nhdsWithin) he).exists
  change 0 < t at htp
  have hf : ∀ᶠ x in 𝓝 (0:ℝ), p.h x * p.r x ^ 3 * t ^ 2 < p.margin x :=
    ((p.sh.continuous.mul (p.sr.continuous.pow 3)).mul
      continuous_const).continuousAt.eventually_lt p.margin_cont.continuousAt hte
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp hf
  let a := min d (b / 2)
  have ha : 0 < a := by unfold a; positivity
  have hab : a < b := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let j := fun x : ℝ => t * Real.smoothTransition (a ^ 2 - x ^ 2)
  have sj : ContDiff ℝ ∞ j :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_id.pow 2)))
  have hj : ∀ x, 0 ≤ j x := fun x => mul_nonneg htp.le (Real.smoothTransition.nonneg _)
  have off : ∀ x, a ≤ |x| → j x = 0 := by
    intro x hx
    have h := pow_le_pow_left₀ ha.le hx 2
    rw [sq_abs] at h
    exact mul_eq_zero_of_right t (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h))
  have near : ∀ x, a < |x| → ∀ᶠ y in 𝓝 x, j y = 0 := by
    intro x hx
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact off y (le_of_lt hy)
  refine ⟨m, j, sj, near (-b) (by rwa [abs_neg, abs_of_pos hb]), near b (by rwa [abs_of_pos hb]),
    hj, stable_of_ground m sj.continuous p.z p.sz ?_, 0, ⟨neg_lt_zero.mpr hb, hb⟩,
    mul_pos htp (Real.smoothTransition.pos_of_pos (by simpa using sq_pos_of_pos ha)), rfl⟩
  intro x hx
  change deriv (fun y => p.slope y + p.r y * p.z y) x + p.h x * p.r x ^ 3 * j x ^ 2 ≤
    -(p.h x * p.r x * p.z x ^ 2)
  rw [p.riccati]
  suffices hl : p.h x * p.r x ^ 3 * j x ^ 2 ≤ p.margin x by linarith
  rcases le_or_gt a |x| with h | h
  · simpa [off x h] using p.margin_nonneg x
  have hin : x ∈ Metric.ball (0 : ℝ) d := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact h.trans_le (min_le_left _ _)
  have hjt : j x ≤ t := mul_le_of_le_one_right htp.le (Real.smoothTransition.le_one _)
  have hr : 0 < p.r x := m.radius x (abs_lt.mp (h.trans hab))
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hj x) hjt 2)
    (mul_nonneg (p.h_pos x).le (pow_nonneg hr.le 3))) (le_of_lt (hsub hin))

/-- A two-sided meridian length bound requiring no derivative control
on the cap interpolation. -/
public theorem length_bounds {b : ℝ} (hb : 0 < b) :
    0 < arc p.h (-b) b ∧
    arc p.h (-b) b ≤ 2 * ((1 + b + p.e) ^ 3 - (1 + p.e) ^ 3) := by
  have hc := p.sh.continuous
  have hab : -b < b := by linarith
  constructor
  · have mono : StrictMonoOn (arc p.h (-b)) (Icc (-b) b) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun x _ => (arc_deriv hc _ x).continuousAt.continuousWithinAt)
        (fun x _ => by rw [(arc_deriv hc _ x).deriv]; exact p.h_pos x)
    simpa [arc] using mono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hy (x : ℝ) : p.h x ≤ 3 * (1 + |x| + p.e) ^ 2 := by
    have he := p.he
    have hs : Real.sqrt (x ^ 2 + p.e ^ 2) ≤ |x| + p.e := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith [sq_abs x, mul_nonneg (abs_nonneg x) he.le]⟩
    calc
      _ ≤ 3 * p.y x ^ 2 := div_le_self (by positivity) (p.B_ge x)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p.y_pos x).le
        (show p.y x ≤ 1 + |x| + p.e by unfold y; linarith) 2) (by norm_num)
  have hl : arc p.h (-b) 0 ≤ (1 + b + p.e)^3 - (1 + p.e)^3 := by
    let F := fun x : ℝ => -((1 - x + p.e)^3)
    let G := fun x : ℝ => 3 * (1 - x + p.e)^2
    have ci : Continuous G := continuous_const.mul
      (((continuous_const.sub continuous_id).add continuous_const).pow 2)
    have df : ∀ x ∈ uIcc (-b) 0, HasDerivAt F (G x) x := by
      intro x _
      convert ((((hasDerivAt_id' x).const_sub 1).add_const p.e).pow 3).neg using 1
      norm_num [G]
    have h := intervalIntegral.integral_mono_on (μ := volume) (neg_nonpos.mpr hb.le)
      (hc.intervalIntegrable _ _) (ci.intervalIntegrable _ _)
      (fun x hx => by simpa [G, abs_of_nonpos hx.2, sub_eq_add_neg] using hy x)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt df (ci.intervalIntegrable _ _)] at h
    simpa [F, arc, sub_eq_add_neg, add_comm] using h
  have hr : arc p.h 0 b ≤ (1 + b + p.e)^3 - (1 + p.e)^3 := by
    let F := fun x : ℝ => (1 + x + p.e)^3
    let G := fun x : ℝ => 3 * (1 + x + p.e)^2
    have ci : Continuous G := continuous_const.mul
      (((continuous_const.add continuous_id).add continuous_const).pow 2)
    have df : ∀ x ∈ uIcc 0 b, HasDerivAt F (G x) x := by
      intro x _
      convert (((hasDerivAt_id' x).const_add 1).add_const p.e).pow 3 using 1
      norm_num [G]
    have h := intervalIntegral.integral_mono_on (μ := volume) hb.le
      (hc.intervalIntegrable _ _) (ci.intervalIntegrable _ _)
      (fun x hx => by simpa [G, abs_of_nonneg hx.1] using hy x)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt df (ci.intervalIntegrable _ _)] at h
    simpa [F, arc] using h
  unfold arc at *
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-b) 0) (hc.intervalIntegrable 0 b)]
  linarith

end TruthMines.Results.SharpHorizonFlattening.Parameters

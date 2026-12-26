module

public import TruthMines.Results.WeakStationaryEnd.Statement
public import TruthMines.Results.StationaryPrehorizonClosure.LogCylinder
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # A circle flux with a closed one-form

The angular component of the closed form need only have zero integral.
The second theorem obtains this directly on the smooth radial disk, with
no choice of a primitive. In the last theorem the first variable is log radius.
-/

open MeasureTheory intervalIntegral Disk

abbrev Field := Plane → ℝ

def mean (P : ℝ) (f : Field) (t : ℝ) := ∫ θ in (0 : ℝ)..P, f (t,θ)

def seam (P : ℝ) (f : Field) := ∀ t : ℝ, f (t,P) = f (t,0)

lemma circleContinuous {f : Field} (hf : Continuous f) (t : ℝ) :
    Continuous (fun θ => f (t,θ)) :=
  hf.comp (continuous_const.prodMk continuous_id)

lemma diffMean {f : Field} (hf : ContDiff ℝ ∞ f) (P t : ℝ) :
    HasDerivAt (mean P f) (mean P (along ex f) t) t := by
  have hc := hf.continuous
  have hd := (smooth_along hf ex).continuous
  have hk := (isCompact_closedBall t 1).prod (isCompact_uIcc (a := (0:ℝ)) (b := P))
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hd.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.closedBall t 1) (bound := fun _ => M)
    (Metric.closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s => (circleContinuous hc s).aestronglyMeasurable)
    ((circleContinuous hc t).intervalIntegrable 0 P)
    ((circleContinuous hd t).aestronglyMeasurable)
    (Eventually.of_forall fun θ hθ s hs => hM (s, θ) ⟨hs, uIoc_subset_uIcc hθ⟩)
    intervalIntegrable_const (Eventually.of_forall fun θ _ s _ => has_x hf s θ)).2

lemma meanAlong {P : ℝ} {f : Field} (hf : ContDiff ℝ ∞ f) (hp : seam P f) (t : ℝ) :
    mean P (along ey f) t = 0 := by
  have hi := (circleContinuous (smooth_along hf ey).continuous t).intervalIntegrable
    (μ := volume) 0 P
  unfold mean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => has_y hf t θ) hi, hp t, sub_self]

lemma meanOfClosed {P : ℝ} {f g : Field} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hp : seam P g) (h0 : ∀ θ, f (0,θ) = 0) (he : along ex f = along ey g) (t : ℝ) :
    mean P f t = 0 := by
  have hd : ∀ r : ℝ, deriv (mean P f) r = 0 := by
    intro r
    rw [(diffMean hf P r).deriv, he, meanAlong hg hp]
  have hh : Differentiable ℝ (mean P f) := fun r => (diffMean hf P r).differentiableAt
  rw [is_const_of_deriv_eq_zero hh hd t 0]
  simp [mean, h0]

lemma growing {P a : ℝ} {f g w : Field} (hP : 0 < P) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hw : Continuous w) (hp : seam P g)
    (hz : ∀ t, mean P w t = 0)
    (he : ∀ q : Plane, q.2 ∈ Icc 0 P → w q ≤ along ex f q + along ey g q + a * f q) :
    Monotone (fun t => exp (a*t) * mean P f t) := by
  have hd (t : ℝ) := (((hasDerivAt_id' t).const_mul a).exp).mul (diffMean hf P t)
  apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
  intro t
  have hx := (circleContinuous (smooth_along hf ex).continuous t).intervalIntegrable
    (μ := volume) 0 P
  have hy := (circleContinuous (smooth_along hg ey).continuous t).intervalIntegrable
    (μ := volume) 0 P
  have hi := (circleContinuous hf.continuous t).intervalIntegrable (μ := volume) 0 P
  have hle : mean P w t ≤ mean P (along ex f) t + mean P (along ey g) t +
      a * mean P f t := by
    unfold mean
    rw [← intervalIntegral.integral_add hx hy, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hx.add hy) (hi.const_mul _)]
    exact intervalIntegral.integral_mono_on hP.le
      ((circleContinuous hw t).intervalIntegrable _ _)
      ((hx.add hy).add (hi.const_mul _)) (fun θ hθ => he (t,θ) hθ)
  rw [hz, meanAlong hg hp, add_zero] at hle
  rw [(hd t).deriv]
  linarith only [mul_nonneg (exp_pos (a*t)).le hle]

theorem noFlux {P a : ℝ} {f g w : Field} (hP : 0 < P) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hw : Continuous w) (hp : seam P g)
    (hz : ∀ t, mean P w t = 0)
    (he : ∀ q : Plane, q.2 ∈ Icc 0 P → w q ≤ along ex f q + along ey g q + a * f q)
    (hl : ∃ t, ∀ θ ∈ Icc 0 P, 0 < f (t,θ))
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ θ ∈ Icc 0 P, exp (a*t) * f (t,θ) ≤ ε) :
    False := by
  obtain ⟨t,ht⟩ := hl
  have hpos : 0 < mean P f t := by
    exact intervalIntegral.integral_pos hP (circleContinuous hf.continuous t).continuousOn
      (fun x hx => (ht x (Ioc_subset_Icc_self hx)).le) ⟨0, (left_mem_Icc.mpr hP.le), ht 0 (left_mem_Icc.mpr hP.le)⟩
  let M := exp (a*t) * mean P f t
  have hm : 0 < M := mul_pos (exp_pos _) hpos
  obtain ⟨s, hs, hb⟩ := ((eventually_ge_atTop t).and
    (hr (M / (2 * P)) (div_pos hm (by positivity)))).exists
  have hi := growing hP hf hg hw hp hz he hs
  have hu : exp (a*s) * mean P f s ≤ M / 2 := by
    have hc := (circleContinuous hf.continuous s).intervalIntegrable (μ := volume) 0 P
    unfold mean
    rw [← intervalIntegral.integral_const_mul]
    apply (intervalIntegral.integral_mono_on hP.le (hc.const_mul (exp (a*s)))
      (intervalIntegrable_const (c := M / (2*P))) hb).trans
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact le_of_eq (by field_simp)
  exact (not_le.mpr (half_lt_self hm)) (hi.trans hu)

end TruthMines.Results.WeakStationaryEnd

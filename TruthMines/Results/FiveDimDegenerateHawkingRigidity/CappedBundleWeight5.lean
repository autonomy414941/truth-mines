/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public noncomputable section

open Filter Set MeasureTheory intervalIntegral
open scoped Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- Continuous transition on a logarithmic radial interval of length
one. A continuously differentiable capped weight and a twice
differentiable phase suffice for the pointwise flux identity. -/
def capSlope5 (s : ℝ) : ℝ := max 0 (min 1 s)

lemma continuous_capSlope5 : Continuous capSlope5 :=
  continuous_const.max (continuous_const.min continuous_id)

lemma capSlope5_nonneg (s : ℝ) : 0≤capSlope5 s := le_max_left _ _

lemma capSlope5_le_one (s : ℝ) : capSlope5 s≤1 :=
  max_le (by norm_num) (min_le_left _ _)

lemma capSlope5_zero {s : ℝ} (hs : s≤0) : capSlope5 s=0 :=
  max_eq_left (le_trans (min_le_right _ _) hs)

lemma capSlope5_one {s : ℝ} (hs : 1≤s) : capSlope5 s=1 := by
  unfold capSlope5
  rw [min_eq_left hs,max_eq_right (by norm_num)]

/-- Integrated transition, zero throughout the inner cap. -/
def capTransitionIntegral5 (s : ℝ) : ℝ := ∫ a in (0:ℝ)..s,capSlope5 a

lemma capTransitionIntegral5_deriv (s : ℝ) :
    HasDerivAt capTransitionIntegral5 (capSlope5 s) s :=
  integral_hasDerivAt_right (continuous_capSlope5.intervalIntegrable _ _)
    continuous_capSlope5.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_capSlope5.continuousAt

lemma continuous_capTransitionIntegral5 : Continuous capTransitionIntegral5 :=
  (show Differentiable ℝ capTransitionIntegral5 from fun s =>
    (capTransitionIntegral5_deriv s).differentiableAt).continuous

lemma capTransitionIntegral5_zero {s : ℝ} (hs : s≤0) :
    capTransitionIntegral5 s=0 := by
  unfold capTransitionIntegral5
  rw [integral_symm]
  have he : (∫ a in s..(0:ℝ),capSlope5 a)=(∫ _ in s..(0:ℝ),(0:ℝ)) := by
    apply integral_congr
    rw [uIcc_of_le hs]
    intro a ha
    exact capSlope5_zero ha.2
  rw [he]\n  simp

lemma capTransitionIntegral5_bounds {s : ℝ} (hs : 0≤s) :
    0≤capTransitionIntegral5 s ∧ capTransitionIntegral5 s≤s := by
  unfold capTransitionIntegral5
  constructor
  · exact integral_nonneg hs fun a _ => capSlope5_nonneg a
  · calc
      (∫ a in (0:ℝ)..s,capSlope5 a)≤∫ _ in (0:ℝ)..s,(1:ℝ) :=
        integral_mono_on hs (continuous_capSlope5.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun a _ => capSlope5_le_one a
      _=s := by simp

/-- In logarithmic radius t = log |ρ|, the transition starts at
log η - 2 log τ. In particular its entire cap-plus-transition lies
within |ρ| ≤ e η/τ², the domain covered by the arithmetic cap. -/
def capLogRadius5 (η τ : ℝ) : ℝ := Real.log η-2*Real.log τ

def cappedLambda5 (δ η τ t : ℝ) : ℝ :=
  τ*Real.exp (-δ*capTransitionIntegral5 (t-capLogRadius5 η τ))

lemma continuous_cappedLambda5 (δ η τ : ℝ) : Continuous (cappedLambda5 δ η τ) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
    (continuous_capTransitionIntegral5.comp (continuous_id.sub continuous_const))))

lemma cappedLambda5_pos {τ : ℝ} (hτ : 0<τ) (δ η t : ℝ) :
    0<cappedLambda5 δ η τ t := mul_pos hτ (Real.exp_pos _)

lemma cappedLambda5_deriv (δ η τ t : ℝ) :
    HasDerivAt (cappedLambda5 δ η τ)
      (-δ*capSlope5 (t-capLogRadius5 η τ)*cappedLambda5 δ η τ t) t := by
  have h := ((capTransitionIntegral5_deriv (t-capLogRadius5 η τ)).comp t
    ((hasDerivAt_id t).sub_const (capLogRadius5 η τ))).const_mul (-δ)
  have he := h.exp.const_mul τ
  convert he using 1
  · rfl
  · unfold cappedLambda5
    simp [Function.comp_def]
    ring

lemma cappedLambda5_constant {δ η τ t : ℝ} (ht : t≤capLogRadius5 η τ) :
    cappedLambda5 δ η τ t=τ := by
  unfold cappedLambda5
  rw [capTransitionIntegral5_zero (sub_nonpos.mpr ht),mul_zero,Real.exp_zero,mul_one]

lemma cappedLambda5_log_deriv_outer {δ η τ t : ℝ}
    (ht : capLogRadius5 η τ+1≤t) :
    HasDerivAt (cappedLambda5 δ η τ) (-δ*cappedLambda5 δ η τ t) t := by
  have h := cappedLambda5_deriv δ η τ t
  rwa [capSlope5_one (by linarith),mul_one] at h

lemma cappedLambda5_uniform_lower {δ η τ t t₀ : ℝ}
    (hδ : 0≤δ) (hτ : 0<τ) (hcap : capLogRadius5 η τ≤t₀) (ht : t≤t₀) :
    τ*Real.exp (-δ*(t₀-capLogRadius5 η τ))≤cappedLambda5 δ η τ t := by
  have hInt : capTransitionIntegral5 (t-capLogRadius5 η τ)≤t₀-capLogRadius5 η τ := by
    by_cases h : t≤capLogRadius5 η τ
    · rw [capTransitionIntegral5_zero (sub_nonpos.mpr h)]
      exact sub_nonneg.mpr hcap
    · exact (capTransitionIntegral5_bounds (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))).2.trans
        (sub_le_sub_right ht _)
  unfold cappedLambda5
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hInt (neg_nonpos.mpr hδ))) hτ.le

/-- The phase and actual logarithmic radial conjugation. -/
def cappedPhase5 (δ η τ t₀ t : ℝ) : ℝ := -(∫ a in t₀..t,cappedLambda5 δ η τ a)

lemma cappedPhase5_deriv (δ η τ t₀ t : ℝ) :
    HasDerivAt (cappedPhase5 δ η τ t₀) (-cappedLambda5 δ η τ t) t :=
  (integral_hasDerivAt_right ((continuous_cappedLambda5 δ η τ).intervalIntegrable _ _)
    (continuous_cappedLambda5 δ η τ).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_cappedLambda5 δ η τ).continuousAt).neg

/-- A fixed radial separation gains an exponentially growing phase gap
as the minimum capped rate tends to infinity. -/
lemma cappedPhase5_difference_lower {δ η τ t₀ a b : ℝ}
    (hδ : 0≤δ) (hτ : 0<τ) (hcap : capLogRadius5 η τ≤t₀)
    (hab : a≤b) (hb : b≤t₀) :
    (b-a)*(τ*Real.exp (-δ*(t₀-capLogRadius5 η τ)))≤
      cappedPhase5 δ η τ t₀ a-cappedPhase5 δ η τ t₀ b := by
  have hcont := continuous_cappedLambda5 δ η τ
  have hsum := integral_add_adjacent_intervals (μ:=volume) (hcont.intervalIntegrable t₀ a)
    (hcont.intervalIntegrable a b)
  have he : cappedPhase5 δ η τ t₀ a-cappedPhase5 δ η τ t₀ b=
      ∫ t in a..b,cappedLambda5 δ η τ t := by
    unfold cappedPhase5
    linarith only [hsum]
  rw [he]
  have hconst : (∫ _ in a..b,τ*Real.exp (-δ*(t₀-capLogRadius5 η τ)))=
      (b-a)*(τ*Real.exp (-δ*(t₀-capLogRadius5 η τ))) := by simp
  rw [←hconst]
  apply integral_mono_on hab (continuous_const.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  intro t ht
  exact cappedLambda5_uniform_lower hδ hτ hcap (ht.2.trans hb)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

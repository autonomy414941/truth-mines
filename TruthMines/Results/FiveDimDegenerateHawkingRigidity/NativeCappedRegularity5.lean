/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceCarlemanWeight5
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public noncomputable section

open Filter Set Real
open scoped ContDiff Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma cappedLambda_contDiff_one5 (δ η τ : ℝ) : ContDiff ℝ 1 (cappedLambda5 δ η τ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x=>(cappedLambda5_deriv δ η τ x).differentiableAt,?_⟩
  have he : deriv (cappedLambda5 δ η τ)=fun t=>-δ*capSlope5 (t-capLogRadius5 η τ)*cappedLambda5 δ η τ t:=
    funext fun t=>(cappedLambda5_deriv δ η τ t).deriv
  rw [he]
  exact (continuous_const.mul (continuous_capSlope5.comp (continuous_id.sub continuous_const))).mul
    (continuous_cappedLambda5 δ η τ)

lemma cappedPhase_contDiff_two5 (δ η τ t₀ : ℝ) : ContDiff ℝ 2 (cappedPhase5 δ η τ t₀) := by
  rw [show (2:ℕ∞ω)=1+1 from rfl,contDiff_succ_iff_deriv]
  refine ⟨fun t=>(cappedPhase5_deriv δ η τ t₀ t).differentiableAt,by simp,?_⟩
  rw [show deriv (cappedPhase5 δ η τ t₀)=fun t=>-cappedLambda5 δ η τ t from funext fun t=>(cappedPhase5_deriv δ η τ t₀ t).deriv]
  exact (cappedLambda_contDiff_one5 δ η τ).neg

lemma nativeCalibratedLog_smooth4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ ∞ (nativeCalibratedLog4 S g) (nativeSignedShell4 S) :=
  ((contDiffOn_calR4 D).mono (fun _ hx=>hx.1)).log fun X hx=>div_ne_zero hx.2 (collingFactor4_pos S g X).ne'

lemma nativeCappedRate_contDiff_one4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (δ η τ : ℝ) :
    ContDiffOn ℝ 1 (nativeCappedRate4 S g δ η τ) (nativeSignedShell4 S) :=
  (cappedLambda_contDiff_one5 δ η τ).comp_contDiffOn ((nativeCalibratedLog_smooth4 D).of_le (by simp))

lemma nativeCappedConjugation_contDiff_two4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (δ η τ t₀ : ℝ) :
    ContDiffOn ℝ 2 (nativeCappedConjugation4 S g δ η τ t₀) (nativeSignedShell4 S) :=
  ((cappedPhase_contDiff_two5 δ η τ t₀).neg.exp).comp_contDiffOn ((nativeCalibratedLog_smooth4 D).of_le (by simp))

def nativeCappedAmplitude4 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (δ η τ t₀ : ℝ) (X : Vec4) : ℝ :=
  Real.exp (cappedPhase5 δ η τ t₀ (nativeCalibratedLog4 S g X))

lemma nativeCappedAmplitude_contDiff_two4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (δ η τ t₀ : ℝ) :
    ContDiffOn ℝ 2 (nativeCappedAmplitude4 S g δ η τ t₀) (nativeSignedShell4 S) :=
  ((cappedPhase_contDiff_two5 δ η τ t₀).exp).comp_contDiffOn ((nativeCalibratedLog_smooth4 D).of_le (by simp))

lemma nativeCappedAmplitude_mul_conjugation4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (δ η τ t₀ : ℝ) (X : Vec4) :
    nativeCappedAmplitude4 S g δ η τ t₀ X*nativeCappedConjugation4 S g δ η τ t₀ X=1 := by
  unfold nativeCappedAmplitude4 nativeCappedConjugation4
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]

lemma cappedLambda_upper5 {δ η τ : ℝ} (hδ : 0≤δ) (hτ : 0<τ) (t : ℝ) :
    cappedLambda5 δ η τ t≤τ := by
  have hI : 0≤capTransitionIntegral5 (t-capLogRadius5 η τ) := by
    by_cases h: t≤capLogRadius5 η τ
    · rw [capTransitionIntegral5_zero (sub_nonpos.mpr h)]
    · exact (capTransitionIntegral5_bounds (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))).1
  unfold cappedLambda5
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) hI)) hτ.le).trans (by rw [mul_one])

lemma cappedLambda_transition_lower5 {δ η τ t : ℝ} (hδ : 0≤δ) (hτ : 0<τ)
    (ht : t≤capLogRadius5 η τ+1) :
    τ*Real.exp (-δ)≤cappedLambda5 δ η τ t := by
  have h:=cappedLambda5_uniform_lower hδ hτ (t₀:=capLogRadius5 η τ+1) (by linarith) ht
  simpa only [add_sub_cancel_left,mul_one] using h

lemma capSlope_outer_radius5 {η τ ρ : ℝ} (hη : 0<η) (hτ : 0<τ)
    (h : Real.exp 1*η/τ^2< |ρ|) :
    capSlope5 (Real.log ρ-capLogRadius5 η τ)=1 := by
  apply capSlope5_one
  have hpos : 0<Real.exp 1*η/τ^2:=by positivity
  have hlog := Real.log_lt_log hpos h
  rw [Real.log_div (mul_ne_zero (Real.exp_pos _).ne' hη.ne') (pow_ne_zero 2 hτ.ne'),
    Real.log_mul (Real.exp_pos _).ne' hη.ne',Real.log_exp,Real.log_pow,Real.log_abs] at hlog
  norm_num at hlog
  unfold capLogRadius5
  linarith

lemma cappedLambda_cap_radius_lower5 {δ η τ ρ : ℝ} (hδ : 0≤δ) (hη : 0<η) (hτ : 0<τ) (hρ : ρ≠0)
    (h : |ρ|≤Real.exp 1*η/τ^2) :
    τ*Real.exp (-δ)≤cappedLambda5 δ η τ (Real.log ρ) := by
  apply cappedLambda_transition_lower5 hδ hτ
  have hlog := Real.log_le_log (abs_pos.mpr hρ) h
  rw [Real.log_div (mul_ne_zero (Real.exp_pos _).ne' hη.ne') (pow_ne_zero 2 hτ.ne'),
    Real.log_mul (Real.exp_pos _).ne' hη.ne',Real.log_exp,Real.log_pow,Real.log_abs] at hlog
  norm_num at hlog
  unfold capLogRadius5
  linarith

/-- The minimum capped rate tends to infinity at fixed outer radius
for precisely the sub-half exponent needed in the arithmetic cap. -/
lemma cappedLambda_min_tendsto5 {δ η : ℝ} (hδ' : δ<1/2) (t₀ : ℝ) :
    Tendsto (fun τ : ℝ=>τ*Real.exp (-δ*(t₀-capLogRadius5 η τ))) atTop atTop := by
  have hp : 0<1-2*δ:=by linarith
  have h := (tendsto_rpow_atTop hp).const_mul_atTop (Real.exp_pos (-δ*(t₀-Real.log η)))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with τ hτ
  calc
    Real.exp (-δ*(t₀-Real.log η))*τ^(1-2*δ)=
        Real.exp (-δ*(t₀-Real.log η)+Real.log τ*(1-2*δ)) := by rw [Real.rpow_def_of_pos hτ,←Real.exp_add]
    _=Real.exp (Real.log τ)*Real.exp (-δ*(t₀-capLogRadius5 η τ)) := by
      rw [←Real.exp_add]
      congr 1
      unfold capLogRadius5
      ring
    _=_:=by rw [Real.exp_log hτ]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity


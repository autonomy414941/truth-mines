/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeCappedRegularity5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceMeasure5
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public noncomputable section

open Filter Finset Function MeasureTheory Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- Compact signed annulus of the actual native shell, defined by
the positive absolute calibrated radius. Neither sign is discarded. -/
def nativeLimitBand5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ) : Set Vec4 :=
  compactNativeShell S ∩ (fun X=>|calR4 S g X|) ⁻¹' Icc (Real.exp a) (Real.exp b)

theorem nativeLimitBand_compact5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (a b : ℝ) :
    IsCompact (nativeLimitBand5 S g a b) := by
  let K := compactNativeShell S
  have hK := compactNativeShell_compact S
  have hρ : ContinuousOn (fun X=>|calR4 S g X|) K :=
    ((contDiffOn_calR4 D).continuousOn.mono (compactNativeShell_subset S)).abs
  have hc := hρ.preimage_isClosed_of_isClosed hK.isClosed (isClosed_Icc (a:=Real.exp a) (b:=Real.exp b))
  exact hK.of_isClosed_subset hc inter_subset_left

lemma nativeLimitBand_signed5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ) :
    nativeLimitBand5 S g a b ⊆ nativeSignedShell4 S := by
  intro X hX
  have hρ : 0 < |calR4 S g X| := (Real.exp_pos a).trans_le hX.2.1
  refine ⟨compactNativeShell_subset S hX.1,fun hr=>?_⟩
  unfold calR4 at hρ
  rw [hr,zero_div,abs_zero] at hρ
  exact (lt_irrefl 0 hρ)

lemma nativeLimitBand_mem_iff5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (a b : ℝ) (X : Vec4) :
    X∈nativeLimitBand5 S g a b ↔
      X∈compactNativeShell S ∧ X∈nativeSignedShell4 S ∧
      a≤nativeCalibratedLog4 S g X ∧ nativeCalibratedLog4 S g X≤b := by
  constructor
  · intro hX
    have hs := nativeLimitBand_signed5 S g a b hX
    have hρ : 0 < |calR4 S g X| := abs_pos.mpr (div_ne_zero hs.2 (collingFactor4_pos S g X).ne')
    refine ⟨hX.1,hs,?_⟩
    unfold nativeCalibratedLog4
    rw [←Real.log_abs]
    exact ⟨(Real.le_log_iff_exp_le hρ).2 hX.2.1,(Real.log_le_iff_le_exp hρ).2 hX.2.2⟩
  · rintro ⟨hK,hs,ha,hb⟩
    have hρ : 0 < |calR4 S g X| := abs_pos.mpr (div_ne_zero hs.2 (collingFactor4_pos S g X).ne')
    unfold nativeCalibratedLog4 at ha hb
    rw [←Real.log_abs] at ha hb
    exact ⟨hK,(Real.le_log_iff_exp_le hρ).1 ha,(Real.log_le_iff_le_exp hρ).1 hb⟩

lemma nativeLimitBand_mono5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {a b c d : ℝ} (hca : c≤a) (hbd : b≤d) :
    nativeLimitBand5 S g a b ⊆ nativeLimitBand5 S g c d := by
  intro X hX
  exact ⟨hX.1,(Real.exp_le_exp.mpr hca).trans hX.2.1,hX.2.2.trans (Real.exp_le_exp.mpr hbd)⟩

/-- Inner and outer cutoff in the actual logarithmic coordinate, with
fixed transition width one. -/
def nativeLogCutoff5 (a : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (t+(N:ℝ)) * (1-Real.smoothTransition (t-a))

lemma nativeLogCutoff_bounds5 (a : ℝ) (N : ℕ) (t : ℝ) :
    0≤nativeLogCutoff5 a N t ∧ nativeLogCutoff5 a N t≤1 := by
  unfold nativeLogCutoff5
  have h₁:=Real.smoothTransition.nonneg (t+(N:ℝ))
  have h₂:=Real.smoothTransition.le_one (t+(N:ℝ))
  have h₃:=Real.smoothTransition.nonneg (t-a)
  have h₄:=Real.smoothTransition.le_one (t-a)
  exact ⟨mul_nonneg h₁ (sub_nonneg.mpr h₄),
    (mul_le_mul h₂ (show 1-Real.smoothTransition (t-a)≤1 by linarith) (sub_nonneg.mpr h₄) zero_le_one).trans_eq (one_mul 1)⟩

lemma nativeLogCutoff_one5 {a t : ℝ} {N : ℕ}
    (hinner : 1-(N:ℝ)≤t) (houter : t≤a) : nativeLogCutoff5 a N t=1 := by
  unfold nativeLogCutoff5
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr houter),sub_zero,mul_one]

lemma nativeLogCutoff_zero_inner5 {a t : ℝ} {N : ℕ} (h : t≤-(N:ℝ)) :
    nativeLogCutoff5 a N t=0 := by
  unfold nativeLogCutoff5
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]

lemma nativeLogCutoff_zero_outer5 {a t : ℝ} {N : ℕ} (h : a+1≤t) :
    nativeLogCutoff5 a N t=0 := by
  unfold nativeLogCutoff5
  rw [Real.smoothTransition.one_of_one_le (x:=t-a) (by linarith),sub_self,mul_zero]

lemma nativeLogCutoff_smooth5 (a : ℝ) (N : ℕ) : ContDiff ℝ ∞ (nativeLogCutoff5 a N) := by
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

/-- Exact difference of the genuine capped phase, valid everywhere. -/
lemma cappedPhase_difference_integral5 (δ η τ t₀ t s : ℝ) :
    cappedPhase5 δ η τ t₀ t-cappedPhase5 δ η τ t₀ s =
      ∫ u in t..s,cappedLambda5 δ η τ u := by
  have hc := continuous_cappedLambda5 δ η τ
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable t₀ t) (hc.intervalIntegrable t s)
  unfold cappedPhase5
  linarith only [hi]

lemma cappedPhase_antitone5 {δ η τ t₀ : ℝ} (hτ : 0<τ) :
    Antitone (cappedPhase5 δ η τ t₀) := by
  intro t s hts
  have h : 0≤∫ u in t..s,cappedLambda5 δ η τ u :=
    intervalIntegral.integral_nonneg hts (fun u _=>(cappedLambda5_pos hτ δ η u).le)
  rw [←cappedPhase_difference_integral5] at h
  linarith

lemma cappedPhase_upper_linear5 {δ η τ t₀ t : ℝ} (hδ : 0≤δ) (hτ : 0<τ) (ht : t≤t₀) :
    cappedPhase5 δ η τ t₀ t≤τ*(t₀-t) := by
  have he := cappedPhase_difference_integral5 δ η τ t₀ t t₀
  have h0 : cappedPhase5 δ η τ t₀ t₀=0 := by simp [cappedPhase5]
  rw [h0,sub_zero] at he
  rw [he]
  calc
    _ ≤ ∫ _ in t..t₀,τ := intervalIntegral.integral_mono_on ht
      ((continuous_cappedLambda5 δ η τ).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun u _=>cappedLambda_upper5 hδ hτ u)
    _ = _ := by simp; ring

lemma nativeCappedAmplitude_sq5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (δ η τ t₀ : ℝ) (X : Vec4) :
    (nativeCappedAmplitude4 S g δ η τ t₀ X)^2=
      Real.exp (2*cappedPhase5 δ η τ t₀ (nativeCalibratedLog4 S g X)) := by
  unfold nativeCappedAmplitude4
  rw [pow_two,←Real.exp_add]
  congr 1
  ring

/-- Uniform geometric constants on the true compact shell. The
first bound compares calibrated and original radius; the second
controls the exact logarithmic density by one inverse power of r. -/
theorem nativeLimitRadiusDensity_bounds5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    ∃ A B : ℝ,0<A ∧ 0≤B ∧
      (∀ X∈compactNativeShell S, |S.r_fn X|≤A*|calR4 S g X|) ∧
      (∀ X∈compactNativeShell S ∩ nativeSignedShell4 S,
        nativeLogDensity4 S X≤B/|S.r_fn X|) := by
  let K := compactNativeShell S
  have hK := compactNativeShell_compact S
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_collingFactor4 D).continuousOn.mono (compactNativeShell_subset S))
  let J (X : Vec4) := |(nativeRayJacobianMatrix4 S X).det|⁻¹
  have hJ : ContDiffOn ℝ ∞ J S.U_shell :=
    ((Coordinate.smooth_det (nativeRayJacobian_smooth4 S)).abs
      (fun X hx=>(nativeRayJacobian_det4 S hx).1)).inv
        (fun X hx=>abs_ne_zero.mpr (nativeRayJacobian_det4 S hx).1)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hJ.continuousOn.mono (compactNativeShell_subset S))
  refine ⟨|A|+1,|B|,by positivity,abs_nonneg _,?_,?_⟩
  · intro X hX
    have hp := collingFactor4_pos S g X
    have he : |S.r_fn X|=collingFactor4 S g X*|calR4 S g X| := by
      unfold calR4
      rw [abs_div,abs_of_pos hp]
      field_simp [hp.ne']
    rw [he]
    have hh : collingFactor4 S g X≤|A|+1 := by
      have hm := hA X hX
      rw [Real.norm_eq_abs,abs_of_pos hp] at hm
      linarith only [hm,le_abs_self A]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  · intro X hX
    have hr : 0 < |S.r_fn X| := abs_pos.mpr hX.2.2
    have hd : 0 < |(nativeRayJacobianMatrix4 S X).det| :=
      abs_pos.mpr (nativeRayJacobian_det4 S hX.2.1).1
    have he : nativeLogDensity4 S X=J X/|S.r_fn X| := by
      unfold nativeLogDensity4 J
      rw [abs_mul]
      field_simp [hr.ne',hd.ne']
    rw [he]
    apply div_le_div_of_nonneg_right _ hr.le
    have hh := hB X hX.1
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hd.le)] at hh
    exact hh.trans (le_abs_self B)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

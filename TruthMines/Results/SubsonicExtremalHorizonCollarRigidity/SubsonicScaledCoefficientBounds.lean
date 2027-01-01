/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicRegularCoefficientJets
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicKillingDensity

/-!
# Uniform scaled derivative bounds on true compact chart strips

A smooth coefficient with the genuine all-generator jet property
remains smooth under the scaled cylindrical derivatives. A
coefficient vanishing at radius zero continues to vanish there
under each scaled derivative, hence the finite derivative errors
are bounded by the signed radius uniformly on compact strips.
Under the actual logarithmic coordinate map these are precisely
the cylindrical derivatives and the O(exp(-t)) estimates.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian

variable {S:HorizonShell4} (c:NormalChart4 S)

lemma regularScaledDerivative_horizon_zero {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {f:E→ℝ} (hf:AllGeneratorFlat (radialCylinder U R) f)
    (hzero:∀ z∈radialCylinder U R,z 1=0→f z=0)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1=0) (i:I) :
    c.regularScaledDerivative Γ i f z=0 := by
  have ho:=radialCylinder_open hU R
  obtain ⟨hsm,hjets⟩:=(allGeneratorFlat_iff ho).mp hf
  by_cases hi:i=0
  · subst i
    simp only [regularScaledDerivative,if_true,radialDivision_horizon hr]
    have h:D 1 (D 0 f) z=0:=hjets 1 z hz hr
    rw [h,mul_zero]
  · by_cases hi':i=1
    · subst i;simp [regularScaledDerivative,hr]
    · simp only [regularScaledDerivative,hi,hi',if_false,hr,zero_div,zero_mul,add_zero]
      exact D_tangent_zero ho hsm hzero hz hr hi'

def regularScaledIter (Γ:E4→ℝ) : List I→(E→ℝ)→E→ℝ
  | [],f=>f
  | i::L,f=>c.regularScaledDerivative Γ i (regularScaledIter Γ L f)

theorem regularScaledIter_flat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {f:E→ℝ} (hf:AllGeneratorFlat (radialCylinder U R) f) (L:List I) :
    AllGeneratorFlat (radialCylinder U R) (c.regularScaledIter Γ L f) := by
  induction L with
  | nil=>exact hf
  | cons i L ih=>
    simpa only [regularScaledIter] using c.regularScaledDerivative_flat hg hU hsub ih i

theorem regularScaledIter_horizon_zero {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {f:E→ℝ} (hf:AllGeneratorFlat (radialCylinder U R) f)
    (hzero:∀ z∈radialCylinder U R,z 1=0→f z=0) (L:List I) :
    ∀ z∈radialCylinder U R,z 1=0→c.regularScaledIter Γ L f z=0 := by
  induction L with
  | nil=>exact hzero
  | cons i L ih=>
    intro z hz hr
    simpa only [regularScaledIter] using c.regularScaledDerivative_horizon_zero hg hU hsub
      (c.regularScaledIter_flat hg hU hsub hf L) ih hz hr i

/-- A common bound for a finite list of scaled derivatives of a
regular true coefficient. -/
theorem regularScaledIter_uniform {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {f:E→ℝ} (hf:AllGeneratorFlat (radialCylinder U R) f)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R) (ls:Finset (List I)) :
    ∃ C≥0,∀ L∈ls,∀ z∈K,|c.regularScaledIter Γ L f z|≤C := by
  have hs (L:List I) := ((allGeneratorFlat_iff (radialCylinder_open hU R)).mp
    (c.regularScaledIter_flat hg hU hsub hf L)).1.continuousOn
  have h (L:List I) : ∃ C:ℝ,∀ z∈K,|c.regularScaledIter Γ L f z|≤C := by
    simpa only [Real.norm_eq_abs] using hK.exists_bound_of_continuousOn (hs L |>.mono hKW)
  choose C hC using h
  refine ⟨∑ L∈ls,max 0 (C L),Finset.sum_nonneg (fun _ _=>le_max_left _ _),?_⟩
  intro L hL z hz
  exact (hC L z hz).trans ((le_max_right _ _).trans (Finset.single_le_sum
    (fun _ _=>le_max_left _ _) hL))

/-- A common O(|r|) bound for a finite list of scaled derivatives of
a coefficient which vanishes at the actual radius-zero slice. -/
theorem regularScaledIter_radial_bound {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {f:E→ℝ} (hf:AllGeneratorFlat (radialCylinder U R) f)
    (hzero:∀ z∈radialCylinder U R,z 1=0→f z=0)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R) (ls:Finset (List I)) :
    ∃ C≥0,∀ L∈ls,∀ z∈K,|c.regularScaledIter Γ L f z|≤C*|z 1| := by
  have hs (L:List I) := ((allGeneratorFlat_iff (radialCylinder_open hU R)).mp
    (c.regularScaledIter_flat hg hU hsub hf L)).1
  have h (L:List I) : ∃ C:ℝ,∀ z∈K,|radialDivision (c.regularScaledIter Γ L f) z|≤C := by
    simpa only [Real.norm_eq_abs] using hK.exists_bound_of_continuousOn
      ((radialDivision_smooth hU (hs L)).continuousOn.mono hKW)
  choose C hC using h
  refine ⟨∑ L∈ls,max 0 (C L),Finset.sum_nonneg (fun _ _=>le_max_left _ _),?_⟩
  intro L hL z hz
  have hzW:=hKW hz
  have he:=radialDivision_eq hU (hs L) hzW
  rw [c.regularScaledIter_horizon_zero hg hU hsub hf hzero L _
    (radialCylinder_scale_unit hzW ⟨le_rfl,zero_le_one⟩) (by simp),sub_zero] at he
  rw [he,abs_mul]
  have hh:= (hC L z hz).trans ((le_max_right _ _).trans (Finset.single_le_sum
    (fun _ _=>le_max_left _ _) hL))
  nlinarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg (z 1))]

/-- The true scaled derivative equals the logarithmic coordinate
derivative under the concrete signed change of coordinates. -/
theorem regularScaledDerivative_log_comp {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U)
    (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {f:E→ℝ} (hf:AllGeneratorFlat (radialCylinder U R) f)
    {z:E} (hz:z∈c.chartLogDomain Γ U R) (i:I) :
    cylDirection (fun y=>logBasisScale y i • e i) (f∘c.chartAffineFromLog Γ sgn) z=
      c.regularScaledDerivative Γ i f (c.chartAffineFromLog Γ sgn z) := by
  let w:=c.chartAffineFromLog Γ sgn z
  have hw:=c.chartAffineFromLog_maps hg hR hsub htrans hs hz
  have hΓ:=c.chartLogDomain_gamma_pos hg hR hsub hz
  have hs0:sgn≠0 := by rcases hs with rfl|rfl <;> norm_num
  have hr:w 1≠0 := by
    unfold w
    rw [c.chartAffineFromLog_radial]
    exact mul_ne_zero (mul_ne_zero hs0 hΓ.ne') (Real.exp_pos _).ne'
  have hF:=((c.chartAffineFromLog_smooth hg.smooth_Γ hR hsub sgn).contDiffAt
    ((chartLogGamma_open hU).mem_nhds hz.1)).differentiableAt (by simp)
  have hd:=(((allGeneratorFlat_iff (radialCylinder_open hU R)).mp hf).1.contDiffAt
    ((radialCylinder_open hU R).mem_nhds hw)).differentiableAt (by simp)
  rw [c.regularScaledDerivative_eq hU hf hw hr i,cylDirection_eq_fderiv,cylDirection_eq_fderiv,
    fderiv_comp z hd hF,ContinuousLinearMap.comp_apply]
  rw [show fderiv ℝ (c.chartAffineFromLog Γ sgn) z (logBasisScale z i • e i)=
    c.chartScaledFrame Γ w i from c.chartAffineFromLog_frame hg hR hU hsub htrans hs hz i]

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

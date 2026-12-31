/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedWaveJet

/-!
# Generator commutation with the actual scaled fields

The calibration is generator-independent, including its angular
derivatives. Consequently each singular scaled vector field is
genuinely generator-independent on its punctured smooth domain.
Ordinary generator differentiation therefore commutes with the
scaled directional derivative. This is needed twice in the
differentiated wave equation and once in transport.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma D_coordinate_translate_invariant {f:E→ℝ} {b z:E}
    (h:∀ y,f (y+b)=f y) (hf:DifferentiableAt ℝ f (z+b)) (i:I) :
    D i f (z+b)=D i f z := by
  have he:f∘(fun y:E=>y+b)=f:=funext h
  have hT:HasFDerivAt (fun y:E=>y+b) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).add_const b
  have hC:=hf.hasFDerivAt.comp z hT
  have hh:(fderiv ℝ f (z+b))=(fderiv ℝ f z) := by
    rw [he,ContinuousLinearMap.comp_id] at hC
    exact hC.fderiv.symm
  unfold D Coordinate.partialAlong
  rw [hh]

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma chartCalibration_D_time_shift (Γ:E4→ℝ) (z:E) (s:ℝ)
    (hg:DifferentiableAt ℝ (c.chartCalibration Γ) (z+s • e 0)) (i:I) :
    D i (c.chartCalibration Γ) (z+s • e 0)=D i (c.chartCalibration Γ) z :=
  D_coordinate_translate_invariant (fun y=>by
    rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add s) y,c.chartCalibration_timeShift]) hg i

lemma chartScaledFrame_D0_zero {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1≠0) (i a:I) :
    D 0 (fun y=>c.chartScaledFrame Γ y i a) z=0 := by
  let V:=radialCylinder U R∩{y:E|y 1≠0}
  have hV:IsOpen V:=(radialCylinder_open hU R).inter (isOpen_ne.preimage
    (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous)
  have hzV:z∈V:=⟨hz,hr⟩
  have hf: DifferentiableAt ℝ (fun y=>c.chartScaledFrame Γ y i a) z :=
    ((c.scaledFrameMatrix_smooth hg hsub hU a i).contDiffAt (hV.mem_nhds hzV)).differentiableAt (by simp)
  have hd:HasFDerivAt (fun y=>c.chartScaledFrame Γ y i a)
    (fderiv ℝ (fun y=>c.chartScaledFrame Γ y i a) z) (z+(0:ℝ) • e 0) := by
    simpa only [zero_smul,add_zero] using hf.hasFDerivAt
  have hline:HasDerivAt (fun s:ℝ=>c.chartScaledFrame Γ (z+s • e 0) i a)
    (D 0 (fun y=>c.chartScaledFrame Γ y i a) z) 0 :=
    by
      have h:=hd.comp_hasDerivAt 0 (affineLine_hasDerivAt z (e 0) 0)
      change HasDerivAt ((fun y=>c.chartScaledFrame Γ y i a) ∘ (fun s:ℝ=>z+s • e 0))
        (fderiv ℝ (fun y=>c.chartScaledFrame Γ y i a) z (e 0)) 0
      exact h
  have hnear:∀ᶠ s:ℝ in 𝓝 0,z+s • e 0∈V := by
    have hc:Continuous (fun s:ℝ=>z+s • e 0):=continuous_const.add (continuous_id.smul continuous_const)
    have hn:V∈𝓝 (z+(0:ℝ) • e 0):=by
      simpa only [zero_smul,add_zero] using hV.mem_nhds hzV
    exact hc.continuousAt.tendsto.eventually (show ∀ᶠ y in 𝓝 (z+(0:ℝ) • e 0),y∈V from hn)
  have he:(fun s:ℝ=>c.chartScaledFrame Γ (z+s • e 0) i a)=ᶠ[𝓝 0]
      (fun _=>c.chartScaledFrame Γ z i a) := by
    filter_upwards [hnear] with s hs
    have hGd:=((c.chartCalibration_smooth hg.smooth_Γ hsub).contDiffAt
      ((radialCylinder_open hU R).mem_nhds hs.1)).differentiableAt (by simp)
    have hD:=c.chartCalibration_D_time_shift Γ z s hGd i
    have hcal:c.chartCalibration Γ (z+s • e 0)=c.chartCalibration Γ z:=by
      rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add s) z,c.chartCalibration_timeShift]
    have hrad:(z+s • e 0) 1=z 1:=by simp [e]
    simp only [chartScaledFrame]
    split
    · simp [hcal,hrad]
    · split
      · simp [hrad]
      · simp [hcal,hrad,hD]
  exact hline.unique ((hasDerivAt_const (0:ℝ) (c.chartScaledFrame Γ z i a)).congr_of_eventuallyEq he)

theorem generator_regularScaledDerivative_commute {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {f:E→ℝ} (hf:AllGeneratorFlat (radialCylinder U R) f)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1≠0) (i:I) :
    D 0 (c.regularScaledDerivative Γ i f) z=
      c.regularScaledDerivative Γ i (D 0 f) z := by
  let V:=radialCylinder U R∩{y:E|y 1≠0}
  have hV:IsOpen V:=(radialCylinder_open hU R).inter (isOpen_ne.preimage
    (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous)
  have hzV:z∈V:=⟨hz,hr⟩
  have hfe:c.regularScaledDerivative Γ i f=ᶠ[𝓝 z]
      cylDirection (fun y=>c.chartScaledFrame Γ y i) f := by
    filter_upwards [hV.mem_nhds hzV] with y hy
    exact c.regularScaledDerivative_eq hU hf hy.1 hy.2 i
  rw [D_congr_nhds hfe,c.regularScaledDerivative_eq hU
    (hf.D (radialCylinder_open hU R) 0) hz hr i]
  exact cylGenerator_commute hV (fun a=>c.scaledFrameMatrix_smooth hg hsub hU a i)
    (fun y hy a=>c.chartScaledFrame_D0_zero hg hU hsub hy.1 hy.2 i a)
    (((allGeneratorFlat_iff (radialCylinder_open hU R)).mp hf).1.mono inter_subset_left) hzV

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

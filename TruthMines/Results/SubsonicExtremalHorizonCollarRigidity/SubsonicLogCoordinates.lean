/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonScaledCalibration
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Actual two-sided logarithmic coordinates

On either signed side of the genuine normal chart, the generator
coordinate is reversed when necessary, and the affine radial
coordinate is `sign * Γ(y) * exp(-t)`. The scaled frame from the
preceding module is exactly the differential of this change of
coordinates applied to the cylindrical basis with scaled generator
direction. This is a change of coordinates of the input metric,
not substitution of a near-horizon model.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian

variable {S:HorizonShell4} (c:NormalChart4 S)

lemma horizonSectionPoint_radialScale (s:ℝ) (z:E) :
    c.horizonSectionPoint (radialScale s z)=c.horizonSectionPoint z := by
  unfold horizonSectionPoint
  rw [radialScale_zero_scale]

lemma chartCalibration_radialScale (Γ:E4→ℝ) (s:ℝ) (z:E) :
    c.chartCalibration Γ (radialScale s z)=c.chartCalibration Γ z := by
  unfold chartCalibration
  rw [c.horizonSectionPoint_radialScale]

lemma chartCalibration_timeShift (Γ:E4→ℝ) (s:ℝ) (z:E) :
    c.chartCalibration Γ (HorizonShell4.vTranslationFlow s z)=c.chartCalibration Γ z := by
  unfold chartCalibration horizonSectionPoint
  congr 2

lemma chartCalibration_add_radial (Γ:E4→ℝ) (s:ℝ) (z:E) :
    c.chartCalibration Γ (z+s • e 1)=c.chartCalibration Γ z := by
  unfold chartCalibration horizonSectionPoint
  congr 2
  funext i
  change radialScale 0 (z+s • e 1) i.succ=radialScale 0 z i.succ
  by_cases hi:i.succ=(1:I)
  · rw [hi]; simp
  · rw [radialScale_other 0 _ hi,radialScale_other 0 _ hi]
    change z i.succ+s*e 1 i.succ=z i.succ
    simp [e,hi]

lemma chartCalibration_radial_derivative (Γ:E4→ℝ) (z:E)
    (hD:DifferentiableAt ℝ (c.chartCalibration Γ) z) :
    D 1 (c.chartCalibration Γ) z=0 := by
  have hd':HasFDerivAt (c.chartCalibration Γ) (fderiv ℝ (c.chartCalibration Γ) z) (z+(0:ℝ) • e 1) := by
    simpa only [zero_smul,add_zero] using hD.hasFDerivAt
  have hline:=hd'.comp_hasDerivAt (0:ℝ) (affineLine_hasDerivAt z (e 1) 0)
  have hline' : HasDerivAt (fun s:ℝ=>c.chartCalibration Γ (z+s • e 1))
      (D 1 (c.chartCalibration Γ) z) 0 := hline
  have hconst : HasDerivAt (fun s:ℝ=>c.chartCalibration Γ (z+s • e 1)) 0 0 := by
    rw [show (fun s:ℝ=>c.chartCalibration Γ (z+s • e 1))=(fun _ :ℝ=>c.chartCalibration Γ z)
      from funext fun s=>c.chartCalibration_add_radial Γ s z]
    exact hasDerivAt_const (0:ℝ) (c.chartCalibration Γ z)
  exact hline'.unique hconst

lemma chartCalibration_time_derivative (Γ:E4→ℝ) (z:E)
    (hD:DifferentiableAt ℝ (c.chartCalibration Γ) z) :
    D 0 (c.chartCalibration Γ) z=0 := by
  have hd':HasFDerivAt (c.chartCalibration Γ) (fderiv ℝ (c.chartCalibration Γ) z) (z+(0:ℝ) • e 0) := by
    simpa only [zero_smul,add_zero] using hD.hasFDerivAt
  have hline:=hd'.comp_hasDerivAt (0:ℝ) (affineLine_hasDerivAt z (e 0) 0)
  have hline' : HasDerivAt (fun s:ℝ=>c.chartCalibration Γ (z+s • e 0))
      (D 0 (c.chartCalibration Γ) z) 0 := hline
  have hconst : HasDerivAt (fun s:ℝ=>c.chartCalibration Γ (z+s • e 0)) 0 0 := by
    have he:(fun s:ℝ=>c.chartCalibration Γ (z+s • e 0))=(fun _ :ℝ=>c.chartCalibration Γ z) := by
      funext s
      rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add s) z]
      exact c.chartCalibration_timeShift Γ s z
    rw [he]
    exact hasDerivAt_const (0:ℝ) (c.chartCalibration Γ z)
  exact hline'.unique hconst

def chartLogDomain (Γ:E4→ℝ) (U:Set E) (R:ℝ) : Set E :=
  {z | radialScale 0 z∈U ∧ c.chartCalibration Γ z*Real.exp (-z 1)<R}

def chartAffineFromLog (Γ:E4→ℝ) (sgn:ℝ) (z:E) : E :=
  z+((sgn-1)*z 0) • e 0+(sgn*c.chartCalibration Γ z*Real.exp (-z 1)-z 1) • e 1

def chartLogFromAffine (Γ:E4→ℝ) (sgn:ℝ) (z:E) : E :=
  z+((sgn-1)*z 0) • e 0+(Real.log (c.chartCalibration Γ z/(sgn*z 1))-z 1) • e 1

@[simp] lemma chartAffineFromLog_time (Γ:E4→ℝ) (sgn:ℝ) (z:E) :
    c.chartAffineFromLog Γ sgn z 0=sgn*z 0 := by simp [chartAffineFromLog,e];ring

@[simp] lemma chartAffineFromLog_radial (Γ:E4→ℝ) (sgn:ℝ) (z:E) :
    c.chartAffineFromLog Γ sgn z 1=sgn*c.chartCalibration Γ z*Real.exp (-z 1) := by
  simp [chartAffineFromLog,e]

lemma chartAffineFromLog_angular (Γ:E4→ℝ) (sgn:ℝ) (z:E) {i:I} (hi0:i≠0) (hi1:i≠1) :
    c.chartAffineFromLog Γ sgn z i=z i := by simp [chartAffineFromLog,e,hi0,hi1]

lemma chartAffineFromLog_gamma (Γ:E4→ℝ) (sgn:ℝ) (z:E) :
    c.chartCalibration Γ (c.chartAffineFromLog Γ sgn z)=c.chartCalibration Γ z := by
  unfold chartAffineFromLog
  rw [c.chartCalibration_add_radial,←congrFun (HorizonShell4.vTranslationFlow_eq_add ((sgn-1)*z 0)) z,
    c.chartCalibration_timeShift]

lemma chartLogDomain_gamma_pos {Ω δ : ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {U:Set E} {R:ℝ} (hR:0<R)
    (hsub:radialCylinder U R⊆c.spacetimeDomain) {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    0<c.chartCalibration Γ z := by
  have hy : radialScale 0 z∈radialCylinder U R := by
    refine ⟨?_,?_⟩
    · simpa only [radialScale_zero_scale] using hz.1
    · simpa using hR
  rw [←c.chartCalibration_radialScale Γ 0 z]
  exact c.chartCalibration_pos hg hsub hy

lemma chartAffineFromLog_maps {Ω δ : ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {U:Set E} {R:ℝ} (hR:0<R)
    (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    c.chartAffineFromLog Γ sgn z∈radialCylinder U R := by
  have hΓ:=c.chartLogDomain_gamma_pos hg hR hsub hz
  have he : radialScale 0 (c.chartAffineFromLog Γ sgn z)=
      HorizonShell4.vTranslationFlow ((sgn-1)*z 0) (radialScale 0 z) := by
    funext i
    by_cases hi:i=0
    · subst i
      rw [radialScale_other 0 _ (by decide),c.chartAffineFromLog_time]
      simp [HorizonShell4.vTranslationFlow,embed4,radialScale,e]
      ring
    by_cases hi':i=1
    · subst i
      simp [HorizonShell4.vTranslationFlow,embed4]
      change 0=radialScale 0 z 1
      simp
    · rw [radialScale_other 0 _ hi',c.chartAffineFromLog_angular _ _ _ hi hi']
      rw [congrFun (HorizonShell4.vTranslationFlow_eq_add ((sgn-1)*z 0)) (radialScale 0 z)]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,Pi.single_apply,hi,if_false,mul_zero,add_zero]
      exact (radialScale_other 0 z hi').symm
  refine ⟨?_,?_⟩
  · rw [he]
    exact (htrans _ _).mp hz.1
  · rw [c.chartAffineFromLog_radial,abs_mul,abs_mul,abs_of_pos hΓ,
      abs_of_pos (Real.exp_pos _),show |sgn|=1 by rcases hs with rfl|rfl <;> norm_num,one_mul]
    exact hz.2

lemma chartLogGamma_smooth {Γ:E4→ℝ} (hΓ:ContDiffOn ℝ ∞ Γ S.U_shell)
    {U:Set E} {R:ℝ} (hR:0<R) (hsub:radialCylinder U R⊆c.spacetimeDomain) :
    ContDiffOn ℝ ∞ (c.chartCalibration Γ) {z:E|radialScale 0 z∈U} := by
  have hsm : ContDiff ℝ ∞ (radialScale 0 : E→E) :=
    radialScale_smooth.comp (contDiff_id.prodMk contDiff_const)
  refine ((c.chartCalibration_smooth hΓ hsub).comp hsm.contDiffOn ?_).congr ?_
  · intro z hz
    refine ⟨?_,?_⟩
    · change radialScale 0 z∈U at hz
      simpa only [radialScale_zero_scale] using hz
    · simpa using hR
  · intro z _
    exact (c.chartCalibration_radialScale Γ 0 z).symm

lemma chartAffineFromLog_smooth {Γ:E4→ℝ} (hΓ:ContDiffOn ℝ ∞ Γ S.U_shell)
    {U:Set E} {R:ℝ} (hR:0<R) (hsub:radialCylinder U R⊆c.spacetimeDomain) (sgn:ℝ) :
    ContDiffOn ℝ ∞ (c.chartAffineFromLog Γ sgn) {z:E|radialScale 0 z∈U} := by
  have hΓs:=c.chartLogGamma_smooth hΓ hR hsub
  have ht (i:I) : ContDiff ℝ ∞ (fun z:E=>z i) := (ContinuousLinearMap.proj i:E→L[ℝ]ℝ).contDiff
  exact (contDiffOn_id.add (((contDiffOn_const.mul (ht 0).contDiffOn)).smul contDiffOn_const)).add
    ((((contDiffOn_const.mul hΓs).mul ((ht 1).neg.exp.contDiffOn)).sub (ht 1).contDiffOn).smul contDiffOn_const)

lemma chartCalibration_add_time (Γ:E4→ℝ) (s:ℝ) (z:E) :
    c.chartCalibration Γ (z+s • e 0)=c.chartCalibration Γ z := by
  rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add s) z]
  exact c.chartCalibration_timeShift Γ s z

private lemma D_translate_invariant {f:E→ℝ} (b:E)
    (hinv:∀ y,f (y+b)=f y) {z:E} (hf:DifferentiableAt ℝ f (z+b)) (i:I) :
    D i f (z+b)=D i f z := by
  have ht:DifferentiableAt ℝ (fun y:E=>y+b) z := differentiableAt_id.add (differentiableAt_const b)
  have he:(f ∘ fun y:E=>y+b)=f := funext hinv
  have h:=fderiv_comp z hf ht
  have hb : fderiv ℝ (fun y:E=>y+b) z=ContinuousLinearMap.id ℝ E := by
    change fderiv ℝ (fun y:E=>id y+b) z=_
    rw [fderiv_add_const,fderiv_id]
  rw [he,hb,ContinuousLinearMap.comp_id] at h
  exact congrArg (fun L:E→L[ℝ]ℝ=>L (e i)) h.symm

lemma chartLogGamma_open {U:Set E} (hU:IsOpen U) :
    IsOpen {z:E|radialScale 0 z∈U} := by
  have hs:Continuous (radialScale 0 : E→E) :=
    radialScale_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  exact hU.preimage hs

lemma chartLogGamma_partial_shift {Γ:E4→ℝ} (hΓ:ContDiffOn ℝ ∞ Γ S.U_shell)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U)
    (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (sgn:ℝ) {z:E} (hz:radialScale 0 z∈U) (i:I) :
    D i (c.chartCalibration Γ) (c.chartAffineFromLog Γ sgn z)=D i (c.chartCalibration Γ) z := by
  let a:=((sgn-1)*z 0) • e 0
  let b:=(sgn*c.chartCalibration Γ z*Real.exp (-z 1)-z 1) • e 1
  let W:={z:E|radialScale 0 z∈U}
  have hW:=chartLogGamma_open hU
  have hs:=c.chartLogGamma_smooth hΓ hR hsub
  have ht (y:E) (s:ℝ) :
      radialScale 0 (y+s • e 0)=HorizonShell4.vTranslationFlow s (radialScale 0 y) := by
    funext j
    by_cases hj:j=0
    · subst j
      simp [HorizonShell4.vTranslationFlow,embed4,radialScale,e]
    by_cases hj':j=1
    · subst j
      rw [congrFun (HorizonShell4.vTranslationFlow_eq_add s) (radialScale 0 y)]
      simp [e]
    · rw [radialScale_other 0 _ hj',congrFun (HorizonShell4.vTranslationFlow_eq_add s) (radialScale 0 y)]
      simp [e,hj,radialScale_other 0 _ hj']
  have hr (y:E) (s:ℝ) : radialScale 0 (y+s • e 1)=radialScale 0 y := by
    funext j
    by_cases hj:j=1
    · subst j; simp
    · rw [radialScale_other 0 _ hj,radialScale_other 0 _ hj]
      simp [e,hj]
  have hza : z+a∈W := by
    change radialScale 0 (z+a)∈U
    rw [show a=((sgn-1)*z 0) • e 0 from rfl,ht]
    exact (htrans _ _).mp hz
  have hzab : z+a+b∈W := by
    change radialScale 0 (z+a+b)∈U
    rw [show b=(sgn*c.chartCalibration Γ z*Real.exp (-z 1)-z 1) • e 1 from rfl,hr]
    exact hza
  have ha := D_translate_invariant a (c.chartCalibration_add_time Γ ((sgn-1)*z 0))
    ((hs.contDiffAt (hW.mem_nhds hza)).differentiableAt (by simp)) i
  have hb := D_translate_invariant b (c.chartCalibration_add_radial Γ
    (sgn*c.chartCalibration Γ z*Real.exp (-z 1)-z 1))
    ((hs.contDiffAt (hW.mem_nhds hzab)).differentiableAt (by simp)) i
  exact hb.trans ha

/-- Each actual cylindrical basis vector, under the coordinate
map, is the corresponding scaled normal-frame vector. Reversal
of the coordinate generator on the negative side cancels its
signed radial factor. -/
theorem chartAffineFromLog_frame {Ω δ : ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U)
    (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R) (i:I) :
    fderiv ℝ (c.chartAffineFromLog Γ sgn) z
      ((if i=0 then Real.exp (z 1) else 1) • e i)=
      c.chartScaledFrame Γ (c.chartAffineFromLog Γ sgn z) i := by
  let W:={z:E|radialScale 0 z∈U}
  have hW:=chartLogGamma_open hU
  have hzW : z∈W := hz.1
  have hΓs:=c.chartLogGamma_smooth hg.smooth_Γ hR hsub
  have hΓd : DifferentiableAt ℝ (c.chartCalibration Γ) z :=
    (hΓs.contDiffAt (hW.mem_nhds hzW)).differentiableAt (by simp)
  have hG:=c.chartLogDomain_gamma_pos hg hR hsub hz
  have hproj (j:I) : DifferentiableAt ℝ (fun y:E=>y j) z :=
    (ContinuousLinearMap.proj j : E→L[ℝ]ℝ).differentiableAt
  have hexp0 : DifferentiableAt ℝ (fun y:E=>Real.exp (-y 1)) z := (hproj 1).neg.exp
  have hcoef : DifferentiableAt ℝ (fun y:E=>sgn*c.chartCalibration Γ y*Real.exp (-y 1)-y 1) z :=
    (((differentiableAt_const sgn).fun_mul hΓd).fun_mul hexp0).fun_sub (hproj 1)
  have htime : DifferentiableAt ℝ (fun y:E=>(sgn-1)*y 0) z :=
    (differentiableAt_const _).fun_mul (hproj 0)
  have htimeV:DifferentiableAt ℝ (fun y:E=>((sgn-1)*y 0) • e 0) z :=
    htime.smul (differentiableAt_const (e 0))
  have hradV:DifferentiableAt ℝ (fun y:E=>(sgn*c.chartCalibration Γ y*Real.exp (-y 1)-y 1) • e 1) z :=
    hcoef.smul (differentiableAt_const (e 1))
  have hsumV:DifferentiableAt ℝ (fun y:E=>y+((sgn-1)*y 0) • e 0) z :=
    differentiableAt_id.add htimeV
  have he : fderiv ℝ (c.chartAffineFromLog Γ sgn) z (e i)=
      e i+((sgn-1)*e i 0) • e 0+
        (sgn*D i (c.chartCalibration Γ) z*Real.exp (-z 1)-
          sgn*c.chartCalibration Γ z*Real.exp (-z 1)*e i 1-e i 1) • e 1 := by
    let p0:E→L[ℝ]ℝ:=ContinuousLinearMap.proj (0:I)
    let p1:E→L[ℝ]ℝ:=ContinuousLinearMap.proj (1:I)
    have ht:=(p0.hasFDerivAt (x:=z)).const_mul (sgn-1)
    have hx:HasFDerivAt (fun y:E=>Real.exp (-y 1))
        (Real.exp (-z 1) • (-p1)) z := p1.hasFDerivAt.neg.exp
    have hrad:=(((hΓd.hasFDerivAt.const_mul sgn).mul hx).sub p1.hasFDerivAt)
    have hh:=((hasFDerivAt_id z).add (ht.smul_const (e 0))).add (hrad.smul_const (e 1))
    change HasFDerivAt (c.chartAffineFromLog Γ sgn) _ z at hh
    rw [hh.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.neg_apply,smul_eq_mul,p0,p1,ContinuousLinearMap.proj_apply]
    change e i+_ • e 0+_ • e 1=_
    unfold D Coordinate.partialAlong
    congr 1 <;> ring

  rw [map_smul,he]
  have hD := c.chartLogGamma_partial_shift hg.smooth_Γ hR hU hsub htrans sgn hz.1 i
  unfold chartScaledFrame
  rw [c.chartAffineFromLog_gamma,c.chartAffineFromLog_radial,hD]
  have hs0 : sgn≠0 := by rcases hs with rfl|rfl <;> norm_num
  have hexp : Real.exp (-z 1)≠0 := (Real.exp_pos _).ne'
  have hsgn : sgn^2=1 := by rcases hs with rfl|rfl <;> norm_num
  funext j
  have hE0 : D 0 (c.chartCalibration Γ) z=0 := c.chartCalibration_time_derivative Γ z hΓd
  have hE1 : D 1 (c.chartCalibration Γ) z=0 := c.chartCalibration_radial_derivative Γ z hΓd
  fin_cases i <;> fin_cases j <;> simp [e,hE0,hE1] <;>
    rw [Real.exp_neg] <;> field_simp [hs0,hG.ne',(Real.exp_pos _).ne'] <;>
    rcases hs with rfl|rfl <;> ring


end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity


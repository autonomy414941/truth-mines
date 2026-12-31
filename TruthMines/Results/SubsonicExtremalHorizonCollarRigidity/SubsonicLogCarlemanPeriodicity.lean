/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanPotential

/-!
# Periodic true logarithmic metric

The two signed charts reverse the generator parameter as
appropriate. The exact period of the pulled-back metric follows
from the actual base symmetry and translation-invariant
Jacobian of the logarithmic coordinate map.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma chartAffineFromLog_time_shift (Γ:E4→ℝ) (sgn s:ℝ) (z:E) :
    c.chartAffineFromLog Γ sgn (z+s • e 0)=c.chartAffineFromLog Γ sgn z+(sgn*s) • e 0 := by
  unfold chartAffineFromLog
  rw [c.chartCalibration_add_time]
  funext i
  fin_cases i <;> simp [e]; ring

lemma chartLogDomain_time_shift {Γ:E4→ℝ} {U:Set E} {R:ℝ}
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {z:E} (hz:z∈c.chartLogDomain Γ U R) (s:ℝ) :
    z+s • e 0∈c.chartLogDomain Γ U R := by
  have he:radialScale 0 (z+s • e 0)=radialScale 0 z+s • e 0 := by
    rw [radialScale_zero_eq_horizonProject,radialScale_zero_eq_horizonProject,horizonProject_time]
  refine ⟨?_,?_⟩
  · rw [he,←congrFun (HorizonShell4.vTranslationFlow_eq_add s) (radialScale 0 z)]
    exact (htrans s (radialScale 0 z)).mp hz.1
  · change c.chartCalibration Γ (z+s • e 0)*Real.exp (-(z+s • e 0) 1)<R
    rw [c.chartCalibration_add_time]
    simpa [e] using hz.2

lemma chartAffineFromLog_fderiv_shift {Γ:E4→ℝ} {sgn s:ℝ} {z:E}
    (hf:DifferentiableAt ℝ (c.chartAffineFromLog Γ sgn) (z+s • e 0)) :
    fderiv ℝ (c.chartAffineFromLog Γ sgn) (z+s • e 0)=
      fderiv ℝ (c.chartAffineFromLog Γ sgn) z := by
  let F:=c.chartAffineFromLog Γ sgn
  let T:=fun y:E=>y+s • e 0
  have ht:DifferentiableAt ℝ T z:=differentiableAt_id.add (differentiableAt_const _)
  have h:=fderiv_comp z hf ht
  have he:F∘T=(fun y=>F y+(sgn*s) • e 0):=funext (c.chartAffineFromLog_time_shift Γ sgn s)
  have ht':fderiv ℝ T z=ContinuousLinearMap.id ℝ E:=by
    change fderiv ℝ (fun y:E=>id y+s • e 0) z=_
    rw [fderiv_add_const,fderiv_id]
  rw [he,ht',ContinuousLinearMap.comp_id,fderiv_add_const] at h
  exact h.symm

lemma chartAffineLog_jacobian_eq {Γ:E4→ℝ} {sgn:ℝ} {z:E}
    (hf:DifferentiableAt ℝ (c.chartAffineFromLog Γ sgn) z) (i j:I) :
    Coordinate.jacobian e (fun a=>(ContinuousLinearMap.proj a:E→L[ℝ]ℝ))
      (c.chartAffineFromLog Γ sgn) z i j=
      fderiv ℝ (c.chartAffineFromLog Γ sgn) z (e j) i := by
  unfold Coordinate.jacobian Coordinate.partialAlong
  change fderiv ℝ ((ContinuousLinearMap.proj i:E→L[ℝ]ℝ) ∘ c.chartAffineFromLog Γ sgn) z (e j)=_
  rw [fderiv_comp z (ContinuousLinearMap.proj i:E→L[ℝ]ℝ).differentiableAt hf,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]

lemma metric_signed_period {Ω:ℝ} {g:MetricField} (hg:GaussianNullVacuumData4 S Ω g)
    (hΩ:Ω≠0) {z:E} (hz:z∈c.spacetimeDomain) {sgn:ℝ} (hs:sgn=1∨sgn= -1) :
    c.metric g (z+(sgn*HorizonShell4.period Ω) • e 0)=c.metric g z := by
  let P:=HorizonShell4.period Ω
  rcases hs with rfl|rfl
  · rw [one_mul,←congrFun (HorizonShell4.vTranslationFlow_eq_add P) z]
    exact c.spacetimeInverse_periodic hg hΩ hz
  · rw [neg_one_mul]
    have hz':z+(-P) • e 0∈c.spacetimeDomain:=by
      change proj4 (z+(-P) • e 0)∈c.coord.target
      have he:proj4 (z+(-P) • e 0)=proj4 z:=by
        funext i;change z i.succ+(-P)*e 0 i.succ=_
        simp [e,proj4]
      rwa [he]
    have h:=c.spacetimeInverse_periodic hg hΩ hz'
    rw [congrFun (HorizonShell4.vTranslationFlow_eq_add P) (z+(-P) • e 0),
      add_assoc,←add_smul,neg_add_cancel,zero_smul,add_zero] at h
    exact h.symm

theorem chartLogMetric_periodic {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    c.chartLogMetric g Γ sgn (z+HorizonShell4.period Ω • e 0)=c.chartLogMetric g Γ sgn z := by
  let P:=HorizonShell4.period Ω
  let z':=z+P • e 0
  have hz':z'∈c.chartLogDomain Γ U R:=c.chartLogDomain_time_shift htrans hz P
  have ho:=c.chartLogDomain_open hg.smooth_Γ hR hU hsub
  have hsm:=c.chartAffineFromLog_smooth hg.smooth_Γ hR hsub sgn
  have hd(y:E)(hy:y∈c.chartLogDomain Γ U R):DifferentiableAt ℝ (c.chartAffineFromLog Γ sgn) y :=
    ((hsm.contDiffAt ((chartLogGamma_open hU).mem_nhds hy.1)).differentiableAt (by simp))
  let J:=Coordinate.jacobian e (fun i=>(ContinuousLinearMap.proj i:E→L[ℝ]ℝ))
    (c.chartAffineFromLog Γ sgn)
  have hJ:J z'=J z:=by
    ext i j
    change Coordinate.jacobian e (fun a=>(ContinuousLinearMap.proj a:E→L[ℝ]ℝ)) (c.chartAffineFromLog Γ sgn) z' i j = Coordinate.jacobian e (fun a=>(ContinuousLinearMap.proj a:E→L[ℝ]ℝ)) (c.chartAffineFromLog Γ sgn) z i j
    rw [c.chartAffineLog_jacobian_eq (hd z' hz'),c.chartAffineLog_jacobian_eq (hd z hz),
      c.chartAffineFromLog_fderiv_shift (hd z' hz')]
  have hF:=c.chartAffineFromLog_time_shift Γ sgn P z
  have hw:=hsub (c.chartAffineFromLog_maps hg hR hsub htrans hs hz)
  have hM:=c.metric_signed_period hg.toGaussianNullVacuumData4 hΩ hw hs
  have h:=c.chartLogMetric_pullback hg hR hU hsub htrans hs hz
  have h':=c.chartLogMetric_pullback hg hR hU hsub htrans hs hz'
  change c.chartLogMetric g Γ sgn z=(J z)ᵀ*c.metric g (c.chartAffineFromLog Γ sgn z)*J z at h
  change c.chartLogMetric g Γ sgn z'=(J z')ᵀ*c.metric g (c.chartAffineFromLog Γ sgn z')*J z' at h'
  rw [h',h,hJ,hF,hM]

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

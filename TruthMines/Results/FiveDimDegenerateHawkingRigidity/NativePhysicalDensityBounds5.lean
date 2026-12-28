/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePhysicalDensity5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativePhysicalDensityCorrection_pos4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈S.U_shell) :
    0<nativePhysicalDensityCorrection4 S g X := by
  unfold nativePhysicalDensityCorrection4
  exact mul_pos (nativeMetricDensity_pos5 (D.vacuum.lorentzian _ (embedSection_maps S hx)).det_neg.ne)
    (abs_pos.mpr (nativeRayJacobian_det4 S hx).1)

lemma nativePhysicalDensityCorrection_smooth4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ ∞ (nativePhysicalDensityCorrection4 S g) S.U_shell := by
  unfold nativePhysicalDensityCorrection4
  exact ((nativeMetricDensity_smooth5 D.vacuum.smooth (fun z hz=>(D.vacuum.lorentzian z hz).det_neg.ne)).comp
      embedSection_smooth.contDiffOn (embedSection_maps S)).mul
    ((Coordinate.smooth_det (nativeRayJacobian_smooth4 S)).abs fun _ hx=>(nativeRayJacobian_det4 S hx).1)

lemma nativeRayJacobian_absDet_drift_zero4 (S : CompactT2HorizonShell3) (a b : ℝ)
    {X : Vec4} (hx : X∈S.U_shell) :
    fderiv ℝ (fun z=>|(nativeRayJacobianMatrix4 S z).det|) X (stationaryTorusGen4 a b X)=0 := by
  let f:=fun z=>|(nativeRayJacobianMatrix4 S z).det|
  have hf : ContDiffOn ℝ ∞ f S.U_shell :=
    (Coordinate.smooth_det (nativeRayJacobian_smooth4 S)).abs fun _ hz=>(nativeRayJacobian_det4 S hz).1
  have h0 : rotT2_4 ((0:ℝ)*a) ((0:ℝ)*b) X=X := by simp [rotT2_4_zero]
  have hd : DifferentiableAt ℝ f (rotT2_4 ((0:ℝ)*a) ((0:ℝ)*b) X) := by
    rw [h0]
    exact ((hf.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp))
  have h := hd.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rotT2_4_at_zero a b X)
  change HasDerivAt (fun t=>f (rotT2_4 (t*a) (t*b) X)) _ 0 at h
  rw [h0,show (fun t=>f (rotT2_4 (t*a) (t*b) X))=fun _=>f X from funext fun t=>by
    unfold f; rw [nativeRayJacobian_det_rotation4 S _ _ hx]] at h
  exact h.unique (hasDerivAt_const (0:ℝ) _)

lemma nativePhysicalDensityCorrection_drift4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈S.U_shell) :
    fderiv ℝ (nativePhysicalDensityCorrection4 S g) X (stationaryTorusGen4 Ω₁ Ω₂ X)=
      |(nativeRayJacobianMatrix4 S X).det| *
        fderiv ℝ (nativeMetricDensity5 g) (embed4_5 0 X) (nativeTorusVector5 Ω₁ Ω₂ (embed4_5 0 X)) := by
  have hμ := nativeMetricDensity_smooth5 D.vacuum.smooth (fun z hz=>(D.vacuum.lorentzian z hz).det_neg.ne)
  have hμd := ((hμ.contDiffAt (S.isOpen_collarDomain5.mem_nhds (embedSection_maps S hx))).differentiableAt (by simp))
  have hμ' : DifferentiableAt ℝ (fun z=>nativeMetricDensity5 g (embed4_5 0 z)) X := by
    change DifferentiableAt ℝ (nativeMetricDensity5 g ∘ embed4_5 0) X
    exact hμd.comp X (embedSection_smooth.differentiable (by simp) X)
  have hJ := (((Coordinate.smooth_det (nativeRayJacobian_smooth4 S)).abs
    (fun _ hz=>(nativeRayJacobian_det4 S hz).1)).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  unfold nativePhysicalDensityCorrection4
  rw [(hμ'.hasFDerivAt.fun_mul hJ.hasFDerivAt).fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,nativeRayJacobian_absDet_drift_zero4 S Ω₁ Ω₂ hx,mul_zero,zero_add]
  change |(nativeRayJacobianMatrix4 S X).det| *
    fderiv ℝ (nativeMetricDensity5 g ∘ (embed4_5 0)) X (stationaryTorusGen4 Ω₁ Ω₂ X)=_
  rw [fderiv_comp X hμd (embedSection_smooth.differentiable (by simp) X),ContinuousLinearMap.comp_apply]
  have he : embed4_5 0=(embed04CLM : Vec4→Vec5) := funext fun w=>(embed04CLM_apply w).symm
  rw [he,ContinuousLinearMap.fderiv,nativeTorusVector_eq5,embed04CLM_apply,proj4_embed4_5]
  rw [embed04CLM_apply]

/-- The density discrepancy seen by the singular torus derivative
is actually regular: its derivative is flat at the full horizon.
This removes the would-be rho-inverse loss in the true
stationary wave versus logarithmic reference measure. -/
theorem nativePhysicalDensityCorrection_drift_flat5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5
      (fun x=>fderiv ℝ (nativePhysicalDensityCorrection4 S g) (proj4 x) (stationaryTorusGen4 Ω₁ Ω₂ (proj4 x))) := by
  have hμ:=nativeMetricDensity_drift_flat5 D
  have h := AmbientFlat5.comp S.isOpen_collarDomain5 S.isOpen_collarDomain5 (fun _ hx=>hx.1) (fun _ hx=>hx.1)
    hμ nativeZeroTimeProjection_smooth5.contDiffOn (nativeZeroTimeProjection_maps5 S) (nativeZeroTimeProjection_horizon5 S)
  have hJ : ContDiffOn ℝ ∞ (fun x=>|(nativeRayJacobianMatrix4 S (proj4 x)).det|) S.collarDomain5 :=
    ((Coordinate.smooth_det (nativeRayJacobian_smooth4 S)).abs (fun _ hx=>(nativeRayJacobian_det4 S hx).1)).comp
      contDiff_proj4.contDiffOn (fun _ hx=>hx)
  apply (h.mul_left S.isOpen_collarDomain5 (fun _ hx=>hx.1) hJ).congr_on S.isOpen_collarDomain5 (fun _ hx=>hx.1)
  intro x hx
  exact (nativePhysicalDensityCorrection_drift4 D hx).symm

lemma nativePhysicalDensityCorrection_inv_compact4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    ∃ C≥0,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→|(nativePhysicalDensityCorrection4 S g X)⁻¹|≤C := by
  have h : ContDiffOn ℝ ∞ (fun x=> (nativePhysicalDensityCorrection4 S g (proj4 x))⁻¹) S.collarDomain5 :=
    (((nativePhysicalDensityCorrection_smooth4 D).inv fun _ hx=>(nativePhysicalDensityCorrection_pos4 D hx).ne').comp
      contDiff_proj4.contDiffOn fun _ hx=>hx)
  obtain ⟨C,hC,hb⟩:=nativeZeroTime_compact_bound5 S h.continuousOn
  refine ⟨C,hC,fun X hx hr=>?_⟩
  have he : embed4_5 0 X∈S.subcollarSet5 (S.r₀/2) := by
    change proj4 (embed4_5 0 X)∈S.U_shell ∧ |S.r_fn (proj4 (embed4_5 0 X))|<_
    simp only [proj4_embed4_5]; exact ⟨hx,hr⟩
  simpa only [proj4_embed4_5] using hb (embed4_5 0 X) he (embed4_5_zero _ _)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity


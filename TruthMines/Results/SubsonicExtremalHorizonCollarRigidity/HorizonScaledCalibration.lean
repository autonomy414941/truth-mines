/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicScaledMetric

/-!
# Exact leading coefficients on the true horizon

The two smooth radial quotients of the metric have precisely the
calibrated horizon values. In the scaled angular frame the derivative
of the calibration factor cancels the gradient term of the original
affine null twist. The leading angular covector is therefore the
actual metric dual of the specified tangent drift.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian

variable {S : HorizonShell4} (c : NormalChart4 S)

lemma horizon_lapse_second_invariant {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω≠0) :
    c.HorizonTimeInvariant (D 1 (D 1 (fun y=>c.metric g y 0 0))) := by
  have hq (a b : Fin 3) := c.horizon_angularMetric_invariant hg hΩ a b
  have hi (a b : Fin 3) := c.horizon_angularInverse_invariant hg hΩ a b
  have ht (a : Fin 3) : c.HorizonTimeInvariant (c.horizonTwist g a) :=
    c.horizon_twist_invariant hg hΩ a
  have hu (a : Fin 3) : c.HorizonTimeInvariant (c.raisedHorizonTwist g a) :=
    HorizonTimeInvariant.sum c Finset.univ (fun b _=>
      HorizonTimeInvariant.mul c (hi a b) (ht b))
  have hD (a b d : Fin 3) :
      c.HorizonTimeInvariant (angularD d (fun z=>c.angularMetric g z a b)) :=
    HorizonTimeInvariant.D_tangential c
      (c.metric_smooth hg (angularIndex a) (angularIndex b)) (hq a b) (angularIndex_ne_radial d)
  have hΓ (a b d : Fin 3) :
      c.HorizonTimeInvariant (fun z=>c.angularConnection g z a b d) := by
    intro s z hz hr
    unfold angularConnection Coordinate.christoffel
    change (1/2:ℝ)*∑ j:Fin 3, (c.angularMetric g (HorizonShell4.vTranslationFlow s z))⁻¹ a j*
      (angularD b (fun y=>c.angularMetric g y d j) (HorizonShell4.vTranslationFlow s z)+
       angularD d (fun y=>c.angularMetric g y b j) (HorizonShell4.vTranslationFlow s z)-
       angularD j (fun y=>c.angularMetric g y b d) (HorizonShell4.vTranslationFlow s z)) =_
    simp_rw [hi _ _ s z hz hr,hD _ _ _ s z hz hr]
  have hN : c.HorizonTimeInvariant (c.horizonTwistNormSq g) :=
    HorizonTimeInvariant.sum c Finset.univ (fun a _=>HorizonTimeInvariant.mul c (ht a) (hu a))
  have hV : c.HorizonTimeInvariant (c.horizonTwistDivergence g) :=
    HorizonTimeInvariant.add c
      (HorizonTimeInvariant.sum c Finset.univ (fun a _=>
        HorizonTimeInvariant.D_tangential c (c.raisedHorizonTwist_smooth hg a)
          (hu a) (angularIndex_ne_radial a)))
      (HorizonTimeInvariant.sum c Finset.univ (fun a _=>
        HorizonTimeInvariant.mul c (HorizonTimeInvariant.sum c Finset.univ (fun b _=>hΓ b b a)) (hu a)))
  intro s z hz hr
  have hzs : HorizonShell4.vTranslationFlow s z∈c.spacetimeDomain := hz
  have hrs : HorizonShell4.vTranslationFlow s z 1=0 := hr
  rw [c.horizon_radial_lapse_eq hg hΩ hzs hrs,c.horizon_radial_lapse_eq hg hΩ hz hr,
    hN s z hz hr,hV s z hz hr]

/-- Angular derivative of the calibration extended by normal
projection, at the actual zero radius. -/
lemma chartCalibration_angular_derivative {Γ : E4→ℝ} (hΓ:ContDiffOn ℝ ∞ Γ S.U_shell)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1=0) (a:Fin 3) :
    let q:=c.horizonSectionPoint z
    let w:=proj4 (fderiv ℝ c.spacetimeInverse z (e (angularIndex a)))
    D (angularIndex a) (c.chartCalibration Γ) z=∑ j:I4,w j*D4 j Γ q := by
  let q:=c.horizonSectionPoint z
  let A:=angularIndex a
  let F:=fun y:E=>Γ (c.coord.symm (proj4 y))
  have hz' := hsub hz
  have hF : ContDiffOn ℝ ∞ F c.spacetimeDomain :=
    hΓ.comp (c.smooth_inv.comp contDiff_proj4.contDiffOn (fun _ hy=>hy))
      (fun _ hy=>c.inverse_mem_shell hy)
  have he : D A (c.chartCalibration Γ) z=D A F z :=
    D_tangent_congr (radialCylinder_open hU R) (c.chartCalibration_smooth hΓ hsub)
      (hF.mono hsub) (fun y _ hy=>by simp [chartCalibration,horizonSectionPoint,radialScale,hy,F])
      hz hr (angularIndex_ne_radial a)
  have hq : q=c.coord.symm (proj4 z) := by simp [q,horizonSectionPoint,radialScale,hr]
  have hdΓ : DifferentiableAt ℝ Γ q :=
    (hΓ.contDiffAt (S.isOpen_shell.mem_nhds (c.horizonSectionPoint_mem hsub hz).1)).differentiableAt (by simp)
  have hΦ : DifferentiableAt ℝ (c.coord.symm : E4→E4) (proj4 z) :=
    (c.smooth_inv.contDiffAt (c.coord.open_target.mem_nhds hz')).differentiableAt (by simp)
  have hΦ₀ : DifferentiableAt ℝ (fun y:E=>c.coord.symm (proj4 y)) z :=
    hΦ.comp z proj4CLM.differentiableAt
  have hD : fderiv ℝ (fun y:E=>c.coord.symm (proj4 y)) z (e A)=
      proj4 (fderiv ℝ c.spacetimeInverse z (e A)) := by
    rw [c.spacetimeInverse_fderiv hz',proj4_embed4]
    have h := congrArg (fun f:E→L[ℝ]E4=>f (e A))
      (fderiv_comp z hΦ proj4CLM.differentiableAt)
    have hp : fderiv ℝ proj4 z=proj4CLM := by
      change fderiv ℝ (proj4CLM:E→E4) z=proj4CLM
      exact ContinuousLinearMap.fderiv _
    simpa only [ContinuousLinearMap.comp_apply,hp,proj4CLM_apply,Function.comp_def] using h
  rw [he]
  unfold D Coordinate.partialAlong F
  change fderiv ℝ (Γ ∘ fun y:E=>c.coord.symm (proj4 y)) z (e A)=_
  rw [fderiv_comp z (hq ▸ hdΓ) hΦ₀,ContinuousLinearMap.comp_apply,hD,←hq]
  let w:=proj4 (fderiv ℝ c.spacetimeInverse z (e A))
  change fderiv ℝ Γ q w=∑ j:I4,w j*D4 j Γ q
  conv_lhs => rw [←sum_e4 w]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _=>by rw [map_smul]; rfl

lemma chartScaledCalibration_at_zero {Ω δ : ℝ} {g : MetricField} {Γ : E4→ℝ} {k : E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {U:Set E} {R:ℝ}
    (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain) {z:E}
    (hz:z∈radialCylinder U R) (hr:z 1=0) (ht:z 0=0) (a:Fin 3) :
    let q:=c.horizonSectionPoint z
    let w:=proj4 (fderiv ℝ c.spacetimeInverse z (e (angularIndex a)))
    c.chartScaledMixed g Γ z a=sectionForm g q (k q) w ∧
    c.chartScaledLapse g Γ z=sectionForm g q (k q) (k q)-Γ q := by
  let q:=c.horizonSectionPoint z
  let w:=proj4 (fderiv ℝ c.spacetimeInverse z (e (angularIndex a)))
  have hq : q=c.coord.symm (proj4 z) := by simp [q,horizonSectionPoint,radialScale,hr]
  have hΓ : 0<Γ q := hg.pos_Γ _ (c.horizonSectionPoint_mem hsub hz)
  have hcal := c.horizon_chart_calibration hg (hsub hz) hr ht a
  change c.horizonTwist g a z=
    (sectionForm g (c.coord.symm (proj4 z)) (k (c.coord.symm (proj4 z))) w-
      ∑ j:I4,w j*D4 j Γ (c.coord.symm (proj4 z)))/Γ (c.coord.symm (proj4 z)) ∧
    (1/2:ℝ)*D 1 (D 1 (fun y=>c.metric g y 0 0)) z=
      (sectionForm g (c.coord.symm (proj4 z)) (k (c.coord.symm (proj4 z)))
        (k (c.coord.symm (proj4 z)))-Γ (c.coord.symm (proj4 z)))/Γ (c.coord.symm (proj4 z))^2 at hcal
  rw [←hq] at hcal
  have hD := c.chartCalibration_angular_derivative hg.smooth_Γ hU hsub hz hr a
  change D (angularIndex a) (c.chartCalibration Γ) z=∑ j:I4,w j*D4 j Γ q at hD
  refine ⟨?_,?_⟩
  · unfold chartScaledMixed
    rw [radialDivision_horizon hr,hD]
    change Γ q*c.horizonTwist g a z+_=_
    rw [hcal.1]
    field_simp [hΓ.ne'] <;> ring
  · unfold chartScaledLapse
    rw [radialDivision_twice_horizon_value hU
      ((c.metric_smooth hg.toGaussianNullVacuumData4 0 0).mono hsub)
      (fun y hy h0=>c.metric_horizon_time_time hg.toGaussianNullVacuumData4 (hsub hy) h0) hz hr,hcal.2]
    change Γ q^2*_=_
    field_simp [hΓ.ne'] <;> rfl

/-- The reference values hold at every generator time by the
previous true horizon invariance, not by assuming stationarity
of the as-yet-unproved collar. -/
theorem chartScaledCalibration_all {Ω δ : ℝ} {g : MetricField} {Γ : E4→ℝ} {k : E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1=0) (a:Fin 3) :
    let q:=c.horizonSectionPoint z
    let w:=proj4 (fderiv ℝ c.spacetimeInverse z (e (angularIndex a)))
    c.chartScaledMixed g Γ z a=sectionForm g q (k q) w ∧
    c.chartScaledLapse g Γ z=sectionForm g q (k q) (k q)-Γ q := by
  let y:=HorizonShell4.vTranslationFlow (-z 0) z
  have hy0 : y 0=0 := by simp [y,HorizonShell4.vTranslationFlow,embed4]
  have hyr : y 1=0 := hr
  have hpr : proj4 y=proj4 z := rfl
  have h0z : radialScale 0 z=z := by simp [radialScale,hr]
  have h0y : radialScale 0 y=y := by simp [radialScale,hyr]
  have hy : y∈radialCylinder U R := by
    refine ⟨?_,?_⟩
    · rw [h0y]
      exact (htrans (-z 0) z).mp (by simpa only [h0z] using hz.1)
    · change |y 1|<R
      rw [hyr,abs_zero]
      exact (abs_nonneg _).trans_lt hz.2
  have hq : c.horizonSectionPoint y=c.horizonSectionPoint z := by
    unfold horizonSectionPoint
    rw [h0y,h0z,hpr]
  have hw : proj4 (fderiv ℝ c.spacetimeInverse y (e (angularIndex a)))=
      proj4 (fderiv ℝ c.spacetimeInverse z (e (angularIndex a))) := by
    rw [c.spacetimeInverse_fderiv (hsub hy),c.spacetimeInverse_fderiv (hsub hz),
      proj4_embed4,proj4_embed4,hpr]
  have hDy := c.chartCalibration_angular_derivative hg.smooth_Γ hU hsub hy hyr a
  have hDz := c.chartCalibration_angular_derivative hg.smooth_Γ hU hsub hz hr a
  dsimp only at hDy hDz
  rw [hq,hw] at hDy
  have hder := hDy.trans hDz.symm
  have hty := c.horizon_twist_invariant hg.toGaussianNullVacuumData4 hΩ a (-z 0) z (hsub hz) hr
  change c.horizonTwist g a y=c.horizonTwist g a z at hty
  have hly := c.horizon_lapse_second_invariant hg.toGaussianNullVacuumData4 hΩ (-z 0) z (hsub hz) hr
  change D 1 (D 1 (fun w=>c.metric g w 0 0)) y=D 1 (D 1 (fun w=>c.metric g w 0 0)) z at hly
  have hmix : c.chartScaledMixed g Γ y a=c.chartScaledMixed g Γ z a := by
    unfold chartScaledMixed
    rw [show c.chartCalibration Γ y=c.chartCalibration Γ z from congrArg Γ hq,radialDivision_horizon hyr,radialDivision_horizon hr,hder]
    change _+_ = _
    rw [show D 1 (fun w=>c.metric g w 0 (angularIndex a)) y=
      D 1 (fun w=>c.metric g w 0 (angularIndex a)) z from hty]
  have hsm := (c.metric_smooth hg.toGaussianNullVacuumData4 0 0).mono hsub
  have hzero : ∀ w∈radialCylinder U R,w 1=0→c.metric g w 0 0=0 :=
    fun w hw hr=>c.metric_horizon_time_time hg.toGaussianNullVacuumData4 (hsub hw) hr
  have hlapse : c.chartScaledLapse g Γ y=c.chartScaledLapse g Γ z := by
    unfold chartScaledLapse chartCalibration
    rw [hq,radialDivision_twice_horizon_value hU hsm hzero hy hyr,
      radialDivision_twice_horizon_value hU hsm hzero hz hr,hly]
  have h := c.chartScaledCalibration_at_zero hg hU hsub hy hyr hy0 a
  dsimp only at h
  rw [hmix,hlapse,hq,hw] at h
  exact h


end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity


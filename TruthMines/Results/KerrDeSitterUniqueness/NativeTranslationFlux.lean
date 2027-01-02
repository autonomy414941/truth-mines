/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RouthianCovariantVariation
import Mathlib.Tactic

/-! # Regular extension of the physical translation flux

Although the axial logarithm has the polar singularity `log sin y`,
the translation fields themselves are smooth. In the flux only
`v p_y` needs its explicit cancellation: `v = sin(y) d_0 H`.
The resulting two smooth functions agree exactly with the physical
bulk-square flux on the exterior. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable (μ:ℝ)(F:RegularTrialFields)

def regularTargetBackground (Λ J:ℝ):TargetBackground where
  ρ:=F.rho
  p:=F.logAxial
  q:=F.conformalLogField
  Y:=F.twist J
  Λ:=Λ

theorem actualTargetBackground_eq_regular (S:Space)(T:GlobalTwist S):
    actualTargetBackground S T=regularTargetBackground (nativeRegularFields S T) S.Λ T.J:=by
  unfold actualTargetBackground regularTargetBackground
  rw [nativeRegularFields_twist]

def translationRegularP (p:OrbitPlane):ℝ:=d μ 0 F.a p
def translationRegularZ (p:OrbitPlane):ℝ:=μ⁻¹*F.Bx p
def translationRegularS (p:OrbitPlane):ℝ:=d μ 0 (fun q=>F.a q+F.b q) p
def translationRegularV (p:OrbitPlane):ℝ:=d μ 0 F.rho p
def translationRegularH (p:OrbitPlane):ℝ:=d μ 0 F.H p

def translationRegularB (J:ℝ)(i:Fin 2)(p:OrbitPlane):ℝ:=
  if i=0 then translationRegularZ μ F p else F.By J p

private theorem d_smooth_global (i:Fin 2){f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (d μ i f):=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem translationRegularP_smooth:ContDiff ℝ ∞ (translationRegularP μ F):=
  d_smooth_global μ 0 F.a_smooth
theorem translationRegularZ_smooth:ContDiff ℝ ∞ (translationRegularZ μ F):=
  contDiff_const.mul F.Bx_smooth
theorem translationRegularS_smooth:ContDiff ℝ ∞ (translationRegularS μ F):=
  d_smooth_global μ 0 (F.a_smooth.add F.b_smooth)
theorem translationRegularV_smooth:ContDiff ℝ ∞ (translationRegularV μ F):=
  d_smooth_global μ 0 F.rho_smooth
theorem translationRegularH_smooth:ContDiff ℝ ∞ (translationRegularH μ F):=
  d_smooth_global μ 0 F.H_smooth
theorem translationRegularB_smooth (J:ℝ)(i:Fin 2):
    ContDiff ℝ ∞ (translationRegularB μ F J i):=by
  fin_cases i
  · exact translationRegularZ_smooth μ F
  · exact F.By_smooth J

theorem d_logAxial_regular {p:OrbitPlane}(hp:p∈Exterior):
    d μ 0 F.logAxial p=translationRegularP μ F p ∧
      d μ 1 F.logAxial p=d μ 1 F.a p+Real.cos p.2/Real.sin p.2:=by
  constructor
  · rw [d0]
    unfold translationRegularP
    rw [d0]
    change μ⁻¹*orbD 0 F.logAxial p=μ⁻¹*orbD 0 F.a p
    rw [F.orbD_logAxial hp]
    simp
  · rw [d1,d1]
    change orbD 1 F.logAxial p=orbD 1 F.a p+Real.cos p.2/Real.sin p.2
    simpa using F.orbD_logAxial hp 1

theorem translationRegularS_eq {p:OrbitPlane}(hp:p∈Exterior):
    d μ 0 F.conformalLogField p=translationRegularS μ F p:=by
  have hO:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have lg:ContDiffAt ℝ ∞ F.logAxial p:=F.logAxial_smoothOn.contDiffAt (hO.mem_nhds hp)
  unfold RegularTrialFields.conformalLogField translationRegularS
  rw [d_sumTwo μ 0 (lg.differentiableAt (by simp)) (F.b_smooth.differentiable (by simp) p),
    d_sumTwo μ 0 (F.a_smooth.differentiable (by simp) p) (F.b_smooth.differentiable (by simp) p)]
  rw [(d_logAxial_regular μ F hp).1]
  rfl

private theorem actual_B_regular (Λ J:ℝ)(i:Fin 2){p:OrbitPlane}(hp:p∈Exterior):
    targetB μ (regularTargetBackground F Λ J) i p=translationRegularB μ F J i p:=by
  have hV:=F.axial_pos hp
  have hsin:Real.sin p.2≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have H:Real.exp (2*F.logAxial p)=(F.axial p)^2:=by
    unfold RegularTrialFields.logAxial
    rw [two_mul,Real.exp_add,Real.exp_log hV,pow_two]
  unfold targetB regularTargetBackground
  rw [H]
  fin_cases i
  · change d μ 0 (F.twist J) p/(2*F.axial p^2)=μ⁻¹*F.Bx p
    rw [d0]
    change μ⁻¹*orbD 0 (F.twist J) p/(2*F.axial p^2)=μ⁻¹*F.Bx p
    rw [(F.twist_rates J p).1]
    unfold RegularTrialFields.axial RegularTrialFields.Bx sineExp sineCoord
    simp only [Fin.isValue,one_ne_zero,ite_false]
    rw [show -2*F.a p= -(F.a p+F.a p) by ring,Real.exp_neg,Real.exp_add]
    field_simp [hsin,Real.exp_ne_zero _]
  · change d μ 1 (F.twist J) p/(2*F.axial p^2)=F.By J p
    rw [d1]
    change orbD 1 (F.twist J) p/(2*F.axial p^2)=F.By J p
    rw [(F.twist_rates J p).2]
    unfold RegularTrialFields.axial RegularTrialFields.By sineExp sineCoord
    simp only [Fin.isValue,one_ne_zero,ite_false]
    rw [show -2*F.a p= -(F.a p+F.a p) by ring,Real.exp_neg,Real.exp_add]
    field_simp [hsin,Real.exp_ne_zero _]

theorem translationRegularV_factor (p:OrbitPlane):
    translationRegularV μ F p=Real.sin p.2*translationRegularH μ F p:=by
  unfold translationRegularV translationRegularH
  rw [d0,d0]
  change μ⁻¹*orbD 0 F.rho p=Real.sin p.2*(μ⁻¹*orbD 0 F.H p)
  rw [F.rho_x]
  ring

theorem translation_fields_regular (Λ J:ℝ){p:OrbitPlane}(hp:p∈Exterior):
    let A:=regularTargetBackground F Λ J
    let T:=translationFields μ A
    T.P p=translationRegularP μ F p ∧
      T.Z p=translationRegularZ μ F p ∧
      T.s p=translationRegularS μ F p ∧
      T.v p=translationRegularV μ F p ∧
      ∀i,B μ T i p=translationRegularB μ F J i p:=by
  dsimp [translationFields,variationFields,regularTargetBackground]
  exact ⟨(d_logAxial_regular μ F hp).1,actual_B_regular μ F Λ J 0 hp,
    translationRegularS_eq μ F hp,rfl,fun i=>actual_B_regular μ F Λ J i hp⟩

/-- Explicit polar regularization of the singular product in the
second flux. The first direction is already a regular derivative. -/
def regularTranslationVdp (i:Fin 2)(p:OrbitPlane):ℝ:=
  if i=0 then translationRegularV μ F p*translationRegularP μ F p
  else translationRegularV μ F p*d μ 1 F.a p+Real.cos p.2*translationRegularH μ F p

theorem regularTranslationVdp_smooth (i:Fin 2):
    ContDiff ℝ ∞ (regularTranslationVdp μ F i):=by
  fin_cases i
  · exact (translationRegularV_smooth μ F).mul (translationRegularP_smooth μ F)
  · exact ((translationRegularV_smooth μ F).mul (d_smooth_global μ 1 F.a_smooth)).add
      ((cosineCoord_smooth 1).mul (translationRegularH_smooth μ F))

theorem regularTranslationVdp_eq (i:Fin 2){p:OrbitPlane}(hp:p∈Exterior):
    regularTranslationVdp μ F i p=translationRegularV μ F p*d μ i F.logAxial p:=by
  fin_cases i
  · change translationRegularV μ F p*translationRegularP μ F p=translationRegularV μ F p*d μ 0 F.logAxial p
    rw [(d_logAxial_regular μ F hp).1]
  · change translationRegularV μ F p*d μ 1 F.a p+Real.cos p.2*translationRegularH μ F p=translationRegularV μ F p*d μ 1 F.logAxial p
    rw [(d_logAxial_regular μ F hp).2,translationRegularV_factor μ F]
    field_simp [(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne']

def regularTranslationC1 (J:ℝ)(i:Fin 2)(p:OrbitPlane):ℝ:=
  d μ i (translationRegularP μ F) p+2*translationRegularB μ F J i p*translationRegularZ μ F p
def regularTranslationC2 (J:ℝ)(i:Fin 2)(p:OrbitPlane):ℝ:=
  d μ i (translationRegularZ μ F) p-2*translationRegularB μ F J i p*translationRegularP μ F p

def regularTranslationFlux (J:ℝ)(i:Fin 2)(p:OrbitPlane):ℝ:=
  translationRegularP μ F p*(F.rho p*regularTranslationC1 μ F J i p)+
  translationRegularZ μ F p*(F.rho p*regularTranslationC2 μ F J i p)+
  regularTranslationVdp μ F i p*translationRegularP μ F p+
  translationRegularV μ F p*translationRegularB μ F J i p*translationRegularZ μ F p+
  (1/2:ℝ)*(translationRegularV μ F p*d μ i (translationRegularS μ F) p-
    translationRegularS μ F p*d μ i (translationRegularV μ F) p)

theorem regularTranslationFlux_smooth (J:ℝ)(i:Fin 2):ContDiff ℝ ∞ (regularTranslationFlux μ F J i):=by
  have P:=translationRegularP_smooth μ F
  have Z:=translationRegularZ_smooth μ F
  have s:=translationRegularS_smooth μ F
  have v:=translationRegularV_smooth μ F
  have B:=translationRegularB_smooth μ F J i
  have C1:ContDiff ℝ ∞ (regularTranslationC1 μ F J i):=
    (d_smooth_global μ i P).add ((contDiff_const.mul B).mul Z)
  have C2:ContDiff ℝ ∞ (regularTranslationC2 μ F J i):=
    (d_smooth_global μ i Z).sub ((contDiff_const.mul B).mul P)
  unfold regularTranslationFlux
  exact ((((P.mul (F.rho_smooth.mul C1)).add (Z.mul (F.rho_smooth.mul C2))).add
    ((regularTranslationVdp_smooth μ F i).mul P)).add ((v.mul B).mul Z)).add
      (contDiff_const.mul ((v.mul (d_smooth_global μ i s)).sub (s.mul (d_smooth_global μ i v))))

theorem regularTranslationFlux_eq (Λ J:ℝ)(i:Fin 2){p:OrbitPlane}(hp:p∈Exterior):
    regularTranslationFlux μ F J i p=
      bulkFlux μ (translationFields μ (regularTargetBackground F Λ J)) i p:=by
  let T:=translationFields μ (regularTargetBackground F Λ J)
  have hO:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have P:T.P=ᶠ[𝓝 p] translationRegularP μ F:=by
    filter_upwards [hO.mem_nhds hp] with q hq
    exact (translation_fields_regular μ F Λ J hq).1
  have Z:T.Z=ᶠ[𝓝 p] translationRegularZ μ F:=by
    filter_upwards [hO.mem_nhds hp] with q hq
    exact (translation_fields_regular μ F Λ J hq).2.1
  have s:T.s=ᶠ[𝓝 p] translationRegularS μ F:=by
    filter_upwards [hO.mem_nhds hp] with q hq
    exact (translation_fields_regular μ F Λ J hq).2.2.1
  have v:T.v=ᶠ[𝓝 p] translationRegularV μ F:=by
    filter_upwards [hO.mem_nhds hp] with q hq
    exact (translation_fields_regular μ F Λ J hq).2.2.2.1
  have B0:= (translation_fields_regular μ F Λ J hp).2.2.2.2 i
  have D1:d μ i T.P p=d μ i (translationRegularP μ F) p:=d_local_eq μ i P
  have D2:d μ i T.Z p=d μ i (translationRegularZ μ F) p:=d_local_eq μ i Z
  have Ds:d μ i T.s p=d μ i (translationRegularS μ F) p:=d_local_eq μ i s
  have Dv:d μ i T.v p=d μ i (translationRegularV μ F) p:=d_local_eq μ i v
  change _=bulkFlux μ T i p
  unfold bulkFlux flux1 flux2 flux3 C1 C2 BulkVariation.T
  -- keep the underlying fields' actual arguments separate during rewriting
  have rhoEq:T.ρ p=F.rho p:=rfl
  rw [rhoEq,P.eq_of_nhds,Z.eq_of_nhds,s.eq_of_nhds,v.eq_of_nhds,B0,D1,D2,Ds,Dv]
  unfold regularTranslationFlux regularTranslationC1 regularTranslationC2
  rw [regularTranslationVdp_eq μ F i hp]
  have pEq:T.p=F.logAxial:=rfl
  rw [pEq]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

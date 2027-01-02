/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConformalGaugeEquations
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFamilyVariationTransfer
import Mathlib.Tactic

/-! # Native regular extension of the pure conformal gauge variation

An odd periodic polar displacement has an exact smooth sine
factor. It cancels the singular cotangent in the logarithmic
target coordinate and retains the sine factor of the Einstein
radius. The genuine pure gauge solution thus belongs to the
same regular variation space as the moving family.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

structure PolarGaugeFactor (G:ConformalGauge) where
  h : OrbitPlane→ℝ
  smooth : ContDiff ℝ ∞ h
  factor : ∀p,G.η p=Real.sin p.2*h p

theorem exists_polarGaugeFactor (G:ConformalGauge)
    (hodd:∀x y,G.η (x,-y)= -G.η (x,y))
    (hper:∀x,Function.Periodic (fun y=>G.η (x,y)) (2*Real.pi)):
    Nonempty (PolarGaugeFactor G):=by
  obtain ⟨h,hs,hfactor⟩:=smooth_divideY G.ηs (fun p hp=>
    SmoothAxisDivision.odd_periodic_vanish (hper p.1) (hodd p.1) hp)
  exact ⟨⟨h,hs,hfactor⟩⟩

variable (μ:ℝ)(F:RegularTrialFields)(G:ConformalGauge)(P:PolarGaugeFactor G)

def regularGaugeP (p:OrbitPlane):ℝ:=
  G.u p*d μ 0 F.a p+G.η p*d μ 1 F.a p+Real.cos p.2*P.h p

def regularGaugeZ (J:ℝ)(p:OrbitPlane):ℝ:=
  G.u p*translationRegularB μ F J 0 p+G.η p*translationRegularB μ F J 1 p

def regularGaugeS (p:OrbitPlane):ℝ:=
  regularGaugeP μ F G P p+gaugeDrift μ G F.b p+gaugeDilation μ G p

def regularGaugeVRad (p:OrbitPlane):ℝ:=
  G.u p*d μ 0 F.H p+G.η p*d μ 1 F.H p+Real.cos p.2*P.h p*F.H p

theorem regularGaugeP_smooth:ContDiff ℝ ∞ (regularGaugeP μ F G P):=
  ((G.us.mul (regularVariation_d_smooth μ 0 F.a_smooth)).add
    (G.ηs.mul (regularVariation_d_smooth μ 1 F.a_smooth))).add
    ((Real.contDiff_cos.comp contDiff_snd).mul P.smooth)

theorem regularGaugeZ_smooth (J:ℝ):ContDiff ℝ ∞ (regularGaugeZ μ F G J):=
  (G.us.mul (translationRegularB_smooth μ F J 0)).add (G.ηs.mul (translationRegularB_smooth μ F J 1))

theorem regularGaugeS_smooth:ContDiff ℝ ∞ (regularGaugeS μ F G P):=
  ((regularGaugeP_smooth μ F G P).add
    ((G.us.mul (regularVariation_d_smooth μ 0 F.b_smooth)).add
      (G.ηs.mul (regularVariation_d_smooth μ 1 F.b_smooth)))).add
    (regularVariation_d_smooth μ 0 G.us)

theorem regularGaugeVRad_smooth:ContDiff ℝ ∞ (regularGaugeVRad μ F G P):=
  ((G.us.mul (regularVariation_d_smooth μ 0 F.H_smooth)).add
    (G.ηs.mul (regularVariation_d_smooth μ 1 F.H_smooth))).add
    (((Real.contDiff_cos.comp contDiff_snd).mul P.smooth).mul F.H_smooth)

def regularGaugeVariation (J:ℝ):RegularVariation where
  P:=regularGaugeP μ F G P
  Z:=regularGaugeZ μ F G J
  s:=regularGaugeS μ F G P
  vRad:=regularGaugeVRad μ F G P
  P_smooth:=regularGaugeP_smooth μ F G P
  Z_smooth:=regularGaugeZ_smooth μ F G J
  s_smooth:=regularGaugeS_smooth μ F G P
  vRad_smooth:=regularGaugeVRad_smooth μ F G P

theorem regularGaugeP_eq (Λ J:ℝ){q:OrbitPlane}(hq:q∈Exterior):
    regularGaugeP μ F G P q=gaugeP μ G (regularTargetBackground F Λ J) q:=by
  have D:=d_logAxial_regular μ F hq
  unfold regularGaugeP gaugeP gaugeDrift regularTargetBackground
  rw [D.1,D.2,P.factor q]
  unfold translationRegularP
  field_simp [(Real.sin_pos_of_pos_of_lt_pi hq.2.1 hq.2.2).ne']
  ring

theorem regularGaugeZ_eq (Λ J:ℝ){q:OrbitPlane}(hq:q∈Exterior):
    regularGaugeZ μ F G J q=gaugeZ μ G (regularTargetBackground F Λ J) q:=by
  have B0:= (translation_fields_regular μ F Λ J hq).2.2.2.2
  unfold gaugeZ regularGaugeZ
  rw [show targetB μ (regularTargetBackground F Λ J) 0 q=translationRegularB μ F J 0 q from B0 0,
    show targetB μ (regularTargetBackground F Λ J) 1 q=translationRegularB μ F J 1 q from B0 1]

theorem regularGaugeS_eq (Λ J:ℝ){q:OrbitPlane}(hq:q∈Exterior):
    regularGaugeS μ F G P q=gaugeS μ G (regularTargetBackground F Λ J) q:=by
  unfold regularGaugeS gaugeS
  rw [regularGaugeP_eq μ F G P Λ J hq]
  have ps:=F.logAxial_smoothOn.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq)
  change gaugeDrift μ G F.logAxial q+gaugeDrift μ G F.b q+gaugeDilation μ G q=
      gaugeDrift μ G (fun p=>F.logAxial p+F.b p) q+gaugeDilation μ G q
  rw [gaugeDrift_sum μ G (ps.differentiableAt (by simp)) (F.b_smooth.differentiable (by simp) q)]

theorem regularGaugeV_eq (Λ J:ℝ)(q:OrbitPlane):
    (regularGaugeVariation μ F G P J).v q=gaugeV μ G (regularTargetBackground F Λ J) q:=by
  have si:ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.sin p.2):=Real.contDiff_sin.comp contDiff_snd
  have h0:d μ 0 F.rho q=Real.sin q.2*d μ 0 F.H q:=by
    change d μ 0 (fun p=>Real.sin p.2*F.H p) q=_
    rw [d_product μ 0 (f:=fun p=>Real.sin p.2) (g:=F.H)
      (si.differentiable (by simp) q) (F.H_smooth.differentiable (by simp) q),d0]
    have E:dxConformal (fun p:OrbitPlane=>Real.sin p.2) q=0:=sineCoord_first 1 0 q
    rw [E,mul_zero,zero_mul,zero_add]
  have h1:d μ 1 F.rho q=Real.cos q.2*F.H q+Real.sin q.2*d μ 1 F.H q:=by
    change d μ 1 (fun p=>Real.sin p.2*F.H p) q=_
    rw [d_product μ 1 (f:=fun p=>Real.sin p.2) (g:=F.H)
      (si.differentiable (by simp) q) (F.H_smooth.differentiable (by simp) q),d1]
    rw [show dyConformal (fun p:OrbitPlane=>Real.sin p.2) q=Real.cos q.2 from sineCoord_first 1 1 q]
  change Real.sin q.2*regularGaugeVRad μ F G P q=gaugeDrift μ G F.rho q
  unfold regularGaugeVRad gaugeDrift
  rw [h0,h1,P.factor q]
  ring

theorem nativeGaugeVariation_equations (S:Space)(Q:GlobalTwist S)(G:ConformalGauge)(P:PolarGaugeFactor G)
    (hcr:GaugeCR S.μ G Exterior){p:OrbitPlane}(hp:p∈Exterior):
    EquationsAt S.μ ((regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J).fields
      (actualTargetBackground S Q)) p:=by
  let F:=nativeRegularFields S Q
  let A:=actualTargetBackground S Q
  have E:A=regularTargetBackground F S.Λ Q.J:=actualTargetBackground_eq_regular S Q
  have ho:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have hρ:0<A.ρ p:=by
    change 0<F.rho p
    rw [nativeRegularFields_rho]
    exact mul_pos (U_pos S hp) (V_pos S hp)
  have rs:ContDiffOn ℝ ∞ A.ρ Exterior:=F.rho_smooth.contDiffOn
  have ps:ContDiffOn ℝ ∞ A.p Exterior:=F.logAxial_smoothOn
  have qs:ContDiffOn ℝ ∞ A.q Exterior:=F.conformalLogField_smoothOn
  have Ys:ContDiffOn ℝ ∞ A.Y Exterior:=Q.smooth.contDiffOn
  have H:=pureGauge_covariantEquations S.μ G A ho hcr rs ps qs Ys
      (fun q hq=>actualTargetBackground_equations S Q hq) hp hρ
  have C:FieldsAgreeOn Exterior ((regularGaugeVariation S.μ F G P Q.J).fields A)
      (variationFields A (gaugeP S.μ G A) (gaugeZ S.μ G A) (gaugeS S.μ G A) (gaugeV S.μ G A)):=by
    refine ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,?_,?_,?_,?_⟩
    · intro q hq
      change regularGaugeP S.μ F G P q=gaugeP S.μ G A q
      rw [E]
      exact regularGaugeP_eq S.μ F G P S.Λ Q.J hq
    · intro q hq
      change regularGaugeZ S.μ F G Q.J q=gaugeZ S.μ G A q
      rw [E]
      exact regularGaugeZ_eq S.μ F G S.Λ Q.J hq
    · intro q hq
      change regularGaugeS S.μ F G P q=gaugeS S.μ G A q
      rw [E]
      exact regularGaugeS_eq S.μ F G P S.Λ Q.J hq
    · intro q _
      change (regularGaugeVariation S.μ F G P Q.J).v q=gaugeV S.μ G A q
      rw [E]
      exact regularGaugeV_eq S.μ F G P S.Λ Q.J q
  exact (C.equations_iff S.μ ho hp).mpr H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

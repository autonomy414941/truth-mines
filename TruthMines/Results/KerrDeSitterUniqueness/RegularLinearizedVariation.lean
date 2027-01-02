/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslationIntegrated
import Mathlib.Tactic

/-! # Regular fixed-charge variation and its extended fluxes

The physical scalar (v) vanishes on the axes, and is represented
as `sin y * vRad`. Unlike the translation special case, its
horizon values are not constrained by this definition. The local
equations and the boundary conditions enter separately.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

structure RegularVariation where
  P : OrbitPlane→ℝ
  Z : OrbitPlane→ℝ
  s : OrbitPlane→ℝ
  vRad : OrbitPlane→ℝ
  P_smooth : ContDiff ℝ ∞ P
  Z_smooth : ContDiff ℝ ∞ Z
  s_smooth : ContDiff ℝ ∞ s
  vRad_smooth : ContDiff ℝ ∞ vRad

namespace RegularVariation
variable (L:RegularVariation)

def v (p:OrbitPlane):ℝ:=Real.sin p.2*L.vRad p

theorem v_smooth:ContDiff ℝ ∞ L.v:=
  (Real.contDiff_sin.comp contDiff_snd).mul L.vRad_smooth

def fields (A:TargetBackground):Fields where
  ρ:=A.ρ
  p:=A.p
  Y:=A.Y
  Λpot:=targetPotential A
  P:=L.P
  Z:=L.Z
  s:=L.s
  v:=L.v
end RegularVariation

theorem regularVariation_d_smooth (μ:ℝ)(i:Fin 2){f:OrbitPlane→ℝ}
    (hf:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (d μ i f):=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

variable (μ:ℝ)(F:RegularTrialFields) (L:RegularVariation)

/-- Smooth extension of `(sin y) h ∂ᵢp`. -/
def polarWeightedDp (h:OrbitPlane→ℝ)(i:Fin 2)(p:OrbitPlane):ℝ:=
  Real.sin p.2*h p*d μ i F.a p+
    if i=0 then 0 else Real.cos p.2*h p

theorem polarWeightedDp_smooth {h:OrbitPlane→ℝ}(hs:ContDiff ℝ ∞ h)(i:Fin 2):
    ContDiff ℝ ∞ (polarWeightedDp μ F h i):=by
  unfold polarWeightedDp
  apply ((Real.contDiff_sin.comp contDiff_snd).mul hs |>.mul
    (regularVariation_d_smooth μ i F.a_smooth)).add
  fin_cases i
  · simpa using (contDiff_const (c:=(0:ℝ)))
  · simpa using (Real.contDiff_cos.comp contDiff_snd).mul hs

theorem polarWeightedDp_eq (h:OrbitPlane→ℝ)(i:Fin 2){p:OrbitPlane}(hp:p∈Exterior):
    polarWeightedDp μ F h i p=Real.sin p.2*h p*d μ i F.logAxial p:=by
  have D:=d_logAxial_regular μ F hp
  fin_cases i
  · simp [polarWeightedDp, D.1,translationRegularP]
  · change Real.sin p.2*h p*d μ 1 F.a p+Real.cos p.2*h p=Real.sin p.2*h p*d μ 1 F.logAxial p
    rw [D.2]
    field_simp [(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne']

def firstLawFlux (J:ℝ)(i:Fin 2)(p:OrbitPlane):ℝ:=
  polarWeightedDp μ F F.H i p*L.P p+
    F.rho p*translationRegularB μ F J i p*L.Z p+
    (1/2:ℝ)*(F.rho p*d μ i L.s p-L.s p*d μ i F.rho p)

theorem firstLawFlux_smooth (J:ℝ)(i:Fin 2):
    ContDiff ℝ ∞ (firstLawFlux μ F L J i):=by
  unfold firstLawFlux
  exact (((polarWeightedDp_smooth μ F F.H_smooth i).mul L.P_smooth).add
    ((F.rho_smooth.mul (translationRegularB_smooth μ F J i)).mul L.Z_smooth)).add
    (contDiff_const.mul ((F.rho_smooth.mul (regularVariation_d_smooth μ i L.s_smooth)).sub
    (L.s_smooth.mul (regularVariation_d_smooth μ i F.rho_smooth))))

theorem firstLawFlux_eq (Λ J:ℝ)(i:Fin 2){p:OrbitPlane}(hp:p∈Exterior):
    firstLawFlux μ F L J i p=
      F.rho p*T μ (L.fields (regularTargetBackground F Λ J)) i p+
      (1/2:ℝ)*(F.rho p*d μ i L.s p-L.s p*d μ i F.rho p):=by
  have B0:= (translation_fields_regular μ F Λ J hp).2.2.2.2 i
  have B1:B μ (L.fields (regularTargetBackground F Λ J)) i p=
      translationRegularB μ F J i p:=B0
  have H:F.rho p=Real.sin p.2*F.H p:=rfl
  unfold firstLawFlux T
  rw [B1,polarWeightedDp_eq μ F F.H i hp]
  change Real.sin p.2*F.H p*d μ i F.logAxial p*L.P p+_+_=_
  rw [←H]
  simp only [RegularVariation.fields,regularTargetBackground]
  ring

theorem firstLawFlux_axis (J:ℝ){p:OrbitPlane}(hy:Real.sin p.2=0)
    (hS:L.s p=2*L.P p):
    firstLawFlux μ F L J 1 p=0:=by
  have hρ:F.rho p=0:=by unfold RegularTrialFields.rho; simp [hy]
  have hρy:d μ 1 F.rho p=Real.cos p.2*F.H p:=by
    change d μ 1 (fun q=>Real.sin q.2*F.H q) p=_
    have H:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=Real.contDiff_sin.comp contDiff_snd
    rw [d_product μ 1 (H.differentiable (by simp) p) (F.H_smooth.differentiable (by simp) p),
      hy,zero_mul,add_zero,d1]
    change orbD 1 (fun q:OrbitPlane=>Real.sin q.2) p*F.H p=_
    rw [show orbD 1 (fun q:OrbitPlane=>Real.sin q.2) p=Real.cos p.2 from sineCoord_first 1 1 p]
  unfold firstLawFlux polarWeightedDp
  simp only [Fin.isValue,one_ne_zero,ite_false,hy,zero_mul,zero_add,hρ,hρy,hS]
  ring

theorem nativeFirstLawFlux_horizon (S:Space)(Q:GlobalTwist S){x y:ℝ}
    (hx:x=0∨x=Real.pi)(hy:y∈Icc 0 Real.pi):
    firstLawFlux S.μ (nativeRegularFields S Q) L Q.J 0 (x,y)=
      -(1/2:ℝ)*Real.cos x*surfaceGravityProfile S (x,0)*meridianDensity S (x,y)*L.s (x,y):=by
  let G:=nativeRegularFields S Q
  have hx0:Real.sin x=0:=by rcases hx with h|h <;> simp [h]
  have hρ:G.rho (x,y)=0:=by simp [RegularTrialFields.rho,RegularTrialFields.H,hx0]
  have hdρ:=nativeTranslationV_horizon S Q hx hy
  change d S.μ 0 G.rho (x,y)=_ at hdρ
  change firstLawFlux S.μ G L Q.J 0 (x,y)=_
  unfold firstLawFlux polarWeightedDp
  have H:Real.sin y*G.H (x,y)=0:=hρ
  simp only [Fin.isValue,ite_true,H,zero_mul,add_zero,zero_add,hρ,hdρ]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

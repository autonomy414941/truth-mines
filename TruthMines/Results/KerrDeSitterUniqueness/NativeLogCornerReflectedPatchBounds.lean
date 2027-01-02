/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedDefects
import Mathlib.Tactic

/-! # Actual normalized mass bounds on both reflected corner patches

The linear interval cost is the cost of a finite collection of true
unit windows. Reflection doubles the one-sided integrals. The source
and gradient densities retain their actual smooth and coercive
definitions, including the appropriate regular edge. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeCornerAxisReflectedRect (a b:ℝ):Set OrbitPlane:=
  Icc a b×ˢ Icc (-(Real.pi/3)) (Real.pi/3)

def nativeCornerHorizonReflectedRect (a b:ℝ):Set OrbitPlane:=
  Icc a b×ˢ Icc (Real.pi/6) (5*Real.pi/6)

/-- All the inequalities here are actual integrals on the indicated
closed rectangle and actual pointwise derivatives on that patch. -/
structure ReflectedCornerPatchBounds (M K C:ℝ)(U:Set OrbitPlane)
    (f sigma:OrbitPlane→ℝ):Prop where
  normalization : 1≤M
  massConstant : 0≤K
  defectConstant : 0≤C
  meas : MeasurableSet U
  smooth : ∀p∈U,ContDiffAt ℝ ∞ f p
  sigmaSmooth : ContDiff ℝ ∞ sigma
  sourceNonneg : ∀p∈U,0≤-conformalLaplacian 1 f p
  sourceIntegrable : IntegrableOn (fun p=>-conformalLaplacian 1 f p) U
  sigmaGradientIntegrable : IntegrableOn (fun p=>Real.sqrt (conformalDot 1 sigma sigma p)) U
  sourceMass : (∫p in U,-conformalLaplacian 1 f p)/M≤K
  sigmaGradientMass : (∫p in U,Real.sqrt (conformalDot 1 sigma sigma p))/M≤K
  defect : ∀p∈U,conformalDot 1 (fun w=>f w-sigma w) (fun w=>f w-sigma w) p≤
    C*(-conformalLaplacian 1 f p)

private theorem corner_sigma_gradient_reflect (S:Space)(left north:Bool){r0 e:ℝ}
    (hr:0<r0)(hEven:logCornerSigma S left north r0∘cornerThetaReflect e=
      logCornerSigma S left north r0)(z:OrbitPlane):
    Real.sqrt (conformalDot 1 (logCornerSigma S left north r0) (logCornerSigma S left north r0)
      (cornerThetaReflect e z))=
      Real.sqrt (conformalDot 1 (logCornerSigma S left north r0) (logCornerSigma S left north r0) z):=by
  have H:=cornerThetaReflect_dot e
    ((logCornerSigma_smooth_reflected S left north hr).differentiable (by simp) (cornerThetaReflect e z))
  rw [hEven] at H
  exact congrArg Real.sqrt H.symm

private theorem corner_source_reflect {f:OrbitPlane→ℝ}{e:ℝ}{z:OrbitPlane}
    (hs:ContDiffAt ℝ ∞ f (cornerThetaReflect e z))(hEven:f∘cornerThetaReflect e=f):
    -conformalLaplacian 1 f (cornerThetaReflect e z)=-conformalLaplacian 1 f z:=by
  have H:=cornerThetaReflect_laplacian e hs
  rw [hEven] at H
  exact congrArg Neg.neg H.symm

private theorem normalized_mass_subset {f:OrbitPlane→ℝ}{U V:Set OrbitPlane}{M K:ℝ}
    (hM:0<M)(hi:IntegrableOn f U)(h0:∀ᵐ p ∂volume.restrict U,0≤f p)
    (hsub:V⊆U)(hMass:(∫p in U,f p)/M≤K):
    IntegrableOn f V∧(∫p in V,f p)/M≤K:=
  ⟨hi.mono_set hsub,(div_le_div_of_nonneg_right (setIntegral_mono_set hi h0
    hsub.eventuallySubset) hM.le).trans hMass⟩

/-- Turn true half-rectangle source and conformal-gradient integrals
into the reflected patch bounds. The angular cutoff is explicit. -/
theorem logCornerAxis_reflected_patch_of_half (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0 B M K a b u:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    (hB:0≤B)(hb:∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B)
    (hM:1≤M)(hK:0≤K)(ha:0≤a)(hu:0≤u)(hu':u<Real.pi/2)
    (hF:IntegrableOn (fun z=>Real.sqrt (conformalDot 1 (logCornerSigma S left north r0)
      (logCornerSigma S left north r0) z)) (Icc a b×ˢ Icc 0 u))
    (hH:IntegrableOn (fun z=>-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z)
      (Icc a b×ˢ Icc 0 u))
    (hFM:(∫ z in Icc a b×ˢ Icc 0 u,Real.sqrt (conformalDot 1 (logCornerSigma S left north r0)
      (logCornerSigma S left north r0) z))/M≤K)
    (hHM:(∫ z in Icc a b×ˢ Icc 0 u,-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z)/M≤K):
    ReflectedCornerPatchBounds M (2*K) (axisDefectConstant B) (Icc a b×ˢ Icc (-u) u)
      (logCornerW S T left north r0 (axisSquareEta B)) (logCornerSigma S left north r0):=by
  let sigma:=logCornerSigma S left north r0
  let W:=logCornerW S T left north r0 (axisSquareEta B)
  let F:=fun z=>Real.sqrt (conformalDot 1 sigma sigma z)
  let H:=fun z=>-conformalLaplacian 1 W z
  let V:=Icc a b×ˢ Icc 0 u
  let U:=Icc a b×ˢ Icc (-u) u
  have hFE(p:OrbitPlane)(_hp:p∈V):F (cornerThetaReflect 0 p)=F p:=
    corner_sigma_gradient_reflect S left north hr (logCornerSigma_reflect_axis S left north r0) p
  have hHE(p:OrbitPlane)(hp:p∈V):H (cornerThetaReflect 0 p)=H p:=by
    have he:(cornerThetaReflect 0 p).2∈Ioo (-(Real.pi/2)) (Real.pi/2):=by
      change 2*0-p.2∈Ioo (-(Real.pi/2)) (Real.pi/2)
      exact ⟨by linarith [hp.2.2],by linarith [hp.2.1,Real.pi_pos]⟩
    exact corner_source_reflect
      (logCornerW_reflected_smoothAt S T left north hr hrx hry _ (z:=cornerThetaReflect 0 p) (ha.trans hp.1.1) he)
      (logCornerW_reflect_axis S T left north r0 _)
  obtain ⟨hFU,hFUE⟩:=cornerThetaReflect_symmetric_integral_right F (e:=0) (a:=a) (b:=b) (u:=u)
    hu hF hFE
  obtain ⟨hHU,hHUE⟩:=cornerThetaReflect_symmetric_integral_right H (e:=0) (a:=a) (b:=b) (u:=u)
    hu hH hHE
  have hR:2*(0:ℝ)-u= -u:=by ring
  rw [hR] at hFU hFUE hHU hHUE
  have hBand(p:OrbitPlane)(hp:p∈U):p.2∈Ioo (-(Real.pi/2)) (Real.pi/2):=
    ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
  refine ⟨hM,mul_nonneg (by norm_num) hK,axisDefectConstant_nonneg B,
    measurableSet_Icc.prod measurableSet_Icc,
    fun p hp=>logCornerW_reflected_smoothAt S T left north hr hrx hry _ (ha.trans hp.1.1) (hBand p hp),
    logCornerSigma_smooth_reflected S left north hr,
    fun p hp=>neg_nonneg.mpr (logCornerW_reflected_superharmonic S T left north hr hrx hry hB hb
      (ha.trans hp.1.1) (hBand p hp)),hHU,hFU,?_,?_,?_⟩
  · change (∫p in U,H p)/M≤2*K
    rw [show (∫p in U,H p)=2*(∫p in V,H p) from hHUE,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hHM (by norm_num)
  · change (∫p in U,F p)/M≤2*K
    rw [show (∫p in U,F p)=2*(∫p in V,F p) from hFUE,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hFM (by norm_num)
  · intro p hp
    exact logCorner_axis_reflected_defect_bound S T left north hr hrx hry hB hb
      (ha.trans hp.1.1) (hBand p hp)

theorem logCornerHorizon_reflected_patch_of_half (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0 M K a b l:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    (hM:1≤M)(hK:0≤K)(ha:0≤a)(hl:0<l)(hl':l≤Real.pi/2)
    (hF:IntegrableOn (fun z=>Real.sqrt (conformalDot 1 (logCornerSigma S left north r0)
      (logCornerSigma S left north r0) z)) (Icc a b×ˢ Icc l (Real.pi/2)))
    (hG:IntegrableOn (fun z=>-conformalLaplacian 1 (logCornerw S T left north r0) z)
      (Icc a b×ˢ Icc l (Real.pi/2)))
    (hFM:(∫ z in Icc a b×ˢ Icc l (Real.pi/2),Real.sqrt (conformalDot 1 (logCornerSigma S left north r0)
      (logCornerSigma S left north r0) z))/M≤K)
    (hGM:(∫ z in Icc a b×ˢ Icc l (Real.pi/2),-conformalLaplacian 1 (logCornerw S T left north r0) z)/M≤K):
    ReflectedCornerPatchBounds M (2*K) 1 (Icc a b×ˢ Icc l (Real.pi-l))
      (logCornerw S T left north r0) (logCornerSigma S left north r0):=by
  let sigma:=logCornerSigma S left north r0
  let w:=logCornerw S T left north r0
  let F:=fun z=>Real.sqrt (conformalDot 1 sigma sigma z)
  let G:=fun z=>-conformalLaplacian 1 w z
  let V:=Icc a b×ˢ Icc l (Real.pi/2)
  let U:=Icc a b×ˢ Icc l (Real.pi-l)
  have hFE(p:OrbitPlane)(_hp:p∈V):F (cornerThetaReflect (Real.pi/2) p)=F p:=
    corner_sigma_gradient_reflect S left north hr (logCornerSigma_reflect_horizon S left north r0) p
  have hGE(p:OrbitPlane)(hp:p∈V):G (cornerThetaReflect (Real.pi/2) p)=G p:=by
    have he:(cornerThetaReflect (Real.pi/2) p).2∈Ioo 0 Real.pi:=by
      change 2*(Real.pi/2)-p.2∈Ioo 0 Real.pi
      exact ⟨by linarith [hp.2.2,Real.pi_pos],by linarith [hp.2.1]⟩
    exact corner_source_reflect
      (logCornerw_reflected_smoothAt S T left north hr hrx hry
        (z:=cornerThetaReflect (Real.pi/2) p) (ha.trans hp.1.1) he)
      (logCornerw_reflect_horizon S T left north r0)
  obtain ⟨hFU,hFUE⟩:=cornerThetaReflect_symmetric_integral_left F (e:=Real.pi/2) (a:=a) (b:=b)
    (l:=l) hl' hF hFE
  obtain ⟨hGU,hGUE⟩:=cornerThetaReflect_symmetric_integral_left G (e:=Real.pi/2) (a:=a) (b:=b)
    (l:=l) hl' hG hGE
  have hR:2*(Real.pi/2)-l=Real.pi-l:=by ring
  rw [hR] at hFU hFUE hGU hGUE
  have hBand(p:OrbitPlane)(hp:p∈U):p.2∈Ioo 0 Real.pi:=
    ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
  refine ⟨hM,mul_nonneg (by norm_num) hK,by norm_num,
    measurableSet_Icc.prod measurableSet_Icc,
    fun p hp=>logCornerw_reflected_smoothAt S T left north hr hrx hry (ha.trans hp.1.1) (hBand p hp),
    logCornerSigma_smooth_reflected S left north hr,
    fun p hp=>neg_nonneg.mpr (logCornerw_reflected_superharmonic S T left north hr hrx hry
      (ha.trans hp.1.1) (hBand p hp)),hGU,hFU,?_,?_,?_⟩
  · change (∫p in U,G p)/M≤2*K
    rw [show (∫p in U,G p)=2*(∫p in V,G p) from hGUE,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hGM (by norm_num)
  · change (∫p in U,F p)/M≤2*K
    rw [show (∫p in U,F p)=2*(∫p in V,F p) from hFUE,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hFM (by norm_num)
  · intro p hp
    change conformalDot 1 (logCornerHorizonDefect S T left north r0)
      (logCornerHorizonDefect S T left north r0) p≤1*(-conformalLaplacian 1 w p)
    simpa only [one_mul] using logCorner_horizon_reflected_defect_bound S T left north hr hrx hry
      (ha.trans hp.1.1) (hBand p hp)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end

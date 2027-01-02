/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualRadialAxialUpperProduct
import Mathlib.Tactic

/-! The actual regular fourth-order twist in all inward axial charts.
The extension of the denominator outside the admitted collar is the
already verified positive even smooth extension. The literal identity
with the native twist holds throughout the admitted signed collar,
including the axis. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def unitPhysicalRegularTwistZ (S:Space)(T:GlobalTwist S)(i right north:Bool)
    (c d:ℝ)(p:OrbitPlane):ℝ:=
  (sineRatio p.2)^4*
    (2*T.J*relativeAxisSign north*(Real.cos p.2+2)/positiveAxisTwistDenominator p.2^2+
      (nativeRegularFields S T).W (unitPhysicalChart S i true right north c d p))

theorem unitPhysicalRegularTwistZ_smooth (S:Space)(T:GlobalTwist S)(i right north:Bool)
    (c d:ℝ):ContDiff ℝ ∞ (unitPhysicalRegularTwistZ S T i right north c d):=by
  have hs:ContDiff ℝ ∞ (fun p:OrbitPlane=>sineRatio p.2):=sineRatio_smooth.comp contDiff_snd
  have hc:ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.cos p.2):=Real.contDiff_cos.comp contDiff_snd
  have hden:ContDiff ℝ ∞ (fun p:OrbitPlane=>positiveAxisTwistDenominator p.2):=
    positiveAxisTwistDenominator_smooth.comp contDiff_snd
  have hw:ContDiff ℝ ∞ ((nativeRegularFields S T).W∘unitPhysicalChart S i true right north c d):=
    (nativeRegularFields S T).W_smooth.comp (unitPhysicalChart_smooth S i true right north c d)
  exact (hs.pow 4).mul
    (((contDiff_const.mul (hc.add contDiff_const)).div (hden.pow 2)
      (fun p=>pow_ne_zero _ (positiveAxisTwistDenominator_pos p.2).ne')).add hw)

private theorem unitPhysical_ownAxis_even {f:OrbitPlane→ℝ}(hf:IsReflectedEven2D f)
    (S:Space)(i right north:Bool)(c d x y:ℝ):
    f (unitPhysicalChart S i true right north c d (x,-y))=
      f (unitPhysicalChart S i true right north c d (x,y)):=by
  rw [unitPhysicalChart_coords,unitPhysicalChart_coords]
  cases north
  · simp only [Bool.false_eq_true,ite_false,ite_true]
    rw [show Real.pi- -y=2*Real.pi-(Real.pi-y) by ring]
    exact (hf _ _).2.2.2
  · simp only [ite_true]
    exact (hf _ _).2.2.1

private theorem unitPhysical_ownHorizon_even {f:OrbitPlane→ℝ}(hf:IsReflectedEven2D f)
    (S:Space)(right north:Bool)(c d x y:ℝ):
    f (unitPhysicalChart S true true right north c d (-x,y))=
      f (unitPhysicalChart S true true right north c d (x,y)):=by
  rw [unitPhysicalChart_coords,unitPhysicalChart_coords]
  cases right
  · simp only [Bool.false_eq_true,ite_false,ite_true,neg_div]
    exact (hf _ _).1
  · simp only [ite_true,neg_div]
    rw [show Real.pi- -(x/S.μ)=2*Real.pi-(Real.pi-x/S.μ) by ring]
    exact (hf _ _).2.1

theorem unitPhysicalRegularTwistZ_evenY (S:Space)(T:GlobalTwist S)(i right north:Bool)
    (c d x y:ℝ):
    unitPhysicalRegularTwistZ S T i right north c d (x,-y)=
      unitPhysicalRegularTwistZ S T i right north c d (x,y):=by
  simp only [unitPhysicalRegularTwistZ,Real.cos_neg,sineRatio_even,positiveAxisTwistDenominator_even,
    unitPhysical_ownAxis_even (nativeRegularFields S T).W_reflected S i right north c d]

theorem unitPhysicalRegularTwistZ_evenX (S:Space)(T:GlobalTwist S)(right north:Bool)
    (c d x y:ℝ):
    unitPhysicalRegularTwistZ S T true right north c d (-x,y)=
      unitPhysicalRegularTwistZ S T true right north c d (x,y):=by
  simp only [unitPhysicalRegularTwistZ,unitPhysical_ownHorizon_even (nativeRegularFields S T).W_reflected S right north c d]

/-- The actual fourth-order vanishing identity also holds at zero. -/
theorem unitPhysicalRegularTwistZ_factor (S:Space)(T:GlobalTwist S)(i right north:Bool)
    (c d:ℝ){p:OrbitPlane}(hy:|p.2|≤1/4):
    p.2^4*unitPhysicalRegularTwistZ S T i right north c d p=
      T.Y (unitPhysicalChart S i true right north c d p)-relativeAxisTwistValue T north:=by
  let A:=unitPhysicalChart S i true right north c d
  let k:=relativeAxisSign north
  have hA:(A p).2=if north then p.2 else Real.pi-p.2:=by
    rw [show A=unitPhysicalChart S i true right north c d from rfl,unitPhysicalChart_coords]
    rfl
  have hcos:Real.cos (A p).2=k*Real.cos p.2:=by
    cases north <;> simp [hA,k,relativeAxisSign,Real.cos_pi_sub]
  have hsin:Real.sin (A p).2=Real.sin p.2:=by
    cases north <;> simp [hA,Real.sin_pi_sub]
  have hY:T.Y (A p)=referenceTwist T.J (A p)+
    (Real.sin (A p).2)^4*(nativeRegularFields S T).W (A p):=
      congrFun (nativeRegularFields_twist S T).symm (A p)
  have href:referenceTwist T.J (A p)-relativeAxisTwistValue T north=
      2*T.J*k*(1-Real.cos p.2)^2*(Real.cos p.2+2):=by
    unfold referenceTwist relativeAxisTwistValue
    rw [hcos]
    cases north <;> simp [k,relativeAxisSign] <;> ring
  have hden:0<1+Real.cos p.2:=by
    rw [←positiveAxisTwistDenominator_eq hy]
    exact positiveAxisTwistDenominator_pos _
  unfold unitPhysicalRegularTwistZ
  rw [positiveAxisTwistDenominator_eq hy]
  change p.2^4*((sineRatio p.2)^4*
      (2*T.J*k*(Real.cos p.2+2)/(1+Real.cos p.2)^2+
        (nativeRegularFields S T).W (A p)))=T.Y (A p)-relativeAxisTwistValue T north
  rw [←mul_assoc,←mul_pow,←sineRatio_factor p.2,hY,hsin]
  have H:Real.sin p.2^2=(1-Real.cos p.2)*(1+Real.cos p.2):=by
    nlinarith [Real.sin_sq_add_cos_sq p.2]
  rw [show Real.sin p.2^4=(Real.sin p.2^2)^2 by ring,H]
  have hr:referenceTwist T.J (A p)=relativeAxisTwistValue T north+
      2*T.J*k*(1-Real.cos p.2)^2*(Real.cos p.2+2):=by linarith only [href]
  rw [hr]
  field_simp [hden.ne']
  ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end

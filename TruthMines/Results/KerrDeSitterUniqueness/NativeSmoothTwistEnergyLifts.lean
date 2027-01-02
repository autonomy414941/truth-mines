/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonAxialProduct3
public import TruthMines.Results.KerrDeSitterUniqueness.NativeDoubleRadialEuclidean22
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripEquations
public import TruthMines.Results.KerrDeSitterUniqueness.RegularCornerForcingCutoff
import all TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripEquations
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalDensity6
import Mathlib.Tactic

/-! The actual twist energy is the sum of the two squared regular
twist rates, including the axes. Their signed periodicity proves
genuine smooth reflected twist energy and its Euclidean radial
lifts. No twist estimate or new source bound is used. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- Signed periodicity of the true native energy, not a separately
specified smooth representative. -/
theorem nativeTwistEnergy_signed (S:Space)(T:GlobalTwist S):
    SignedPeriodic (twistEnergy S T) 1 1:=by
  have X:SignedPeriodic (fun p=>(compactnessTwistX S T p)^2) 1 1:=by
    simpa only [one_pow,neg_one_sq] using (twistX_signed S T).pow 2
  have Y:SignedPeriodic (fun p=>(compactnessTwistY S T p)^2) 1 1:=by
    simpa only [one_pow,neg_one_sq] using (twistY_signed S T).pow 2
  rw [funext (compactness_twist_energy S T)]
  exact X.add Y

theorem nativeTwistEnergy_smooth (S:Space)(T:GlobalTwist S):
    ContDiff ℝ ∞ (twistEnergy S T):=
  (nativeTwistEnergy_signed S T).smooth

theorem nativeTwistEnergy_reflected (S:Space)(T:GlobalTwist S):
    IsReflectedEven2D (twistEnergy S T):=
  RegularTrialFields.even_reflected (nativeTwistEnergy_signed S T)

/-- Actual corner energy in its two signed inward coordinates. -/
theorem cornerPhysicalTwistEnergy_smooth (S:Space)(T:GlobalTwist S)(right north:Bool):
    ContDiff ℝ ∞ (twistEnergy S T∘cornerPhysicalOrbit S right north):=
  (nativeTwistEnergy_smooth S T).comp (cornerPhysicalOrbit_smooth S right north)

theorem cornerPhysicalTwistEnergy_even (S:Space)(T:GlobalTwist S)(right north:Bool):
    DoublyEven (twistEnergy S T∘cornerPhysicalOrbit S right north):=
  ⟨cornerPhysicalOrbit_evenX S right north (nativeTwistEnergy_reflected S T),
    cornerPhysicalOrbit_evenY S right north (nativeTwistEnergy_reflected S T)⟩

theorem cornerPhysicalTwistEnergy_lift22_smooth (S:Space)(T:GlobalTwist S)(right north:Bool):
    ContDiff ℝ ∞ (lift22 (twistEnergy S T∘cornerPhysicalOrbit S right north)):=
  lift22_smooth (cornerPhysicalTwistEnergy_smooth S T right north)
    (cornerPhysicalTwistEnergy_even S T right north)

/-- Single-radial corner lift with first coordinate radial. -/
theorem cornerPhysicalTwistEnergy_lift3_smooth (S:Space)(T:GlobalTwist S)(right north:Bool):
    ContDiff ℝ ∞ (lift3 (twistEnergy S T∘cornerPhysicalOrbit S right north)):=
  lift3_smooth (cornerPhysicalTwistEnergy_smooth S T right north)
    (cornerPhysicalTwistEnergy_even S T right north).1

/-- Single-radial corner lift with second coordinate radial, using
the genuine normal-first meridian interchange. -/
theorem cornerPhysicalTwistEnergy_swap_lift3_smooth (S:Space)(T:GlobalTwist S)(right north:Bool):
    ContDiff ℝ ∞ (lift3 (fun p=>twistEnergy S T (cornerPhysicalOrbit S right north (p.2,p.1)))):=
  lift3_smooth ((cornerPhysicalTwistEnergy_smooth S T right north).comp
    (contDiff_snd.prodMk contDiff_fst))
    (fun x y=>(cornerPhysicalTwistEnergy_even S T right north).2 y x)

theorem axisPhysicalTwistEnergy_smooth (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ):
    ContDiff ℝ ∞ (twistEnergy S T∘axisPhysicalOrbit S north c):=
  (nativeTwistEnergy_smooth S T).comp (axisPhysicalOrbit_smooth S north c)

theorem axisPhysicalTwistEnergy_even (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)(x y:ℝ):
    twistEnergy S T (axisPhysicalOrbit S north c (-x,y))=
      twistEnergy S T (axisPhysicalOrbit S north c (x,y)):=by
  rw [axisPhysicalOrbit_coords,axisPhysicalOrbit_coords]
  cases north
  · simp only [Bool.false_eq_true,ite_false]
    rw [show Real.pi- -x=2*Real.pi-(Real.pi-x) by ring]
    exact (nativeTwistEnergy_reflected S T _ _).2.2.2
  · exact (nativeTwistEnergy_reflected S T _ _).2.2.1

theorem axisPhysicalTwistEnergy_lift3_smooth (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ):
    ContDiff ℝ ∞ (lift3 (twistEnergy S T∘axisPhysicalOrbit S north c)):=
  lift3_smooth (axisPhysicalTwistEnergy_smooth S T north c)
    (axisPhysicalTwistEnergy_even S T north c)

theorem horizonPhysicalTwistEnergy_smooth (S:Space)(T:GlobalTwist S)(right:Bool)(d:ℝ):
    ContDiff ℝ ∞ (twistEnergy S T∘horizonTranslatedOrbit S right d):=
  (nativeTwistEnergy_smooth S T).comp (horizonTranslatedOrbit_smooth S right d)

theorem horizonPhysicalTwistEnergy_even (S:Space)(T:GlobalTwist S)(right:Bool)(d x y:ℝ):
    twistEnergy S T (horizonTranslatedOrbit S right d (-x,y))=
      twistEnergy S T (horizonTranslatedOrbit S right d (x,y)):=
  horizonOrbit_even S right (nativeTwistEnergy_reflected S T) x (d+y)

theorem horizonPhysicalTwistEnergy_lift3_smooth (S:Space)(T:GlobalTwist S)(right:Bool)(d:ℝ):
    ContDiff ℝ ∞ (lift3 (twistEnergy S T∘horizonTranslatedOrbit S right d)):=
  lift3_smooth (horizonPhysicalTwistEnergy_smooth S T right d)
    (horizonPhysicalTwistEnergy_even S T right d)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end

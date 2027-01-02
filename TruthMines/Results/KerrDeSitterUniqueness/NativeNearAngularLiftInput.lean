/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearAngularDensityMoments
import Mathlib.Tactic

/-! The actual flat meridian majorant for the radial horizon equation.
The local logarithm derivative is evaluated only at a genuinely positive
density. Both the meridian and the lifted density have their true smooth
derivatives; the logarithm is not assumed smooth on a global zero set. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem nearAngular_radialPoint_scale {r:ℝ}(hr:0<r)(z:E₃):
    radialPoint (r•z)=euclideanPlane (r•radialSignedFlatProjection 0 z):=by
  rw [radialSignedFlatProjection3_eq]
  apply Prod.ext
  · change ‖radialProj (r•z)‖=r*‖radialProj z‖
    rw [map_smul,norm_smul,Real.norm_of_nonneg hr.le]
  · rfl

/-- The true log-density gradient norm on the lifted unit ball is the
actual flat meridian norm through the genuine two-plus-one projection. -/
theorem nearAngular_horizon_logDensity_gradient_eq
    (S:Space)(right north:Bool)(c d:ℝ){r:ℝ}(hr:0<r)(z:E₃)
    (hp:0<nearAngularDensity S true right north c d r (radialSignedFlatProjection 0 z)):
    ‖fderiv ℝ (fun x:E₃=>Real.log (unitPhysicalQ S true false right false c
      (nearAngularCenter north d) (radialPoint (r•x)))) z‖=
    ‖fderiv ℝ (fun x=>Real.log (nearAngularDensity S true right north c d r x))
      (radialSignedFlatProjection 0 z)‖:=by
  let f:=fun p:OrbitPlane=>unitPhysicalQ S true false right false c (nearAngularCenter north d) (r•p)
  have fs:ContDiff ℝ ∞ f:=
    (unitPhysicalQ_smooth S true false right false c (nearAngularCenter north d)).comp
      (contDiff_id.const_smul r)
  have fe(x y:ℝ):f (-x,y)=f (x,y):=by
    unfold f
    change unitPhysicalQ S true false right false c (nearAngularCenter north d) (r*(-x),r*y)=
      unitPhysicalQ S true false right false c (nearAngularCenter north d) (r*x,r*y)
    rw [unitPhysicalQ_horizon,unitPhysicalQ_horizon,mul_neg,horizonDensityProfile_even]
  have E:nearAngularDensity S true right north c d r=f∘euclideanPlane:=by
    funext x;unfold nearAngularDensity f;rw [map_smul];rfl
  have L:(fun x:E₃=>unitPhysicalQ S true false right false c (nearAngularCenter north d)
      (radialPoint (r•x)))=lift3 f:=by
    funext x;unfold lift3 f;rw [nearAngular_radialPoint_scale hr, map_smul,radialSignedFlatProjection3_eq,
      microscopicEuclidean_plane]
  rw [E] at hp ⊢
  have hv:lift3 f z=(f∘euclideanPlane) (radialSignedFlatProjection 0 z):=by
    rw [radialSignedFlatProjection3_eq]
    change f (radialPoint z)=f (euclideanPlane (microscopicEuclidean (radialPoint z)))
    rw [microscopicEuclidean_plane]
  have hs:=lift3_smooth fs fe
  have hd₀:DifferentiableAt ℝ (lift3 f) z:=hs.differentiable (by simp) _
  have hd₁:DifferentiableAt ℝ (f∘euclideanPlane) (radialSignedFlatProjection 0 z):=
    (fs.comp euclideanPlane.contDiff).differentiable (by simp) _
  have LL:(fun x:E₃=>Real.log (unitPhysicalQ S true false right false c (nearAngularCenter north d) (radialPoint (r•x))))=
      fun x=>Real.log (lift3 f x):=funext fun x=>congrArg Real.log (congrFun L x)
  rw [LL,(hd₀.hasFDerivAt.log (hv.symm ▸ hp.ne')).fderiv,
    (hd₁.hasFDerivAt.log hp.ne').fderiv,norm_smul,norm_smul,hv,
    lift3_fderiv_norm fs fe]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end

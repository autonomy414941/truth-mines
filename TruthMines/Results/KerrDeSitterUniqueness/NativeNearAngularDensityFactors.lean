/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearAngularAffineGeometry
import Mathlib.Tactic

/-! Literal divided-density factors in the three actual near-axis
configurations. No division by a vanishing horizon radius is used. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def nearAngularDensity (S:Space)(i right north:Bool)(c d r:ℝ)(z:E₂):ℝ :=
  unitPhysicalQ S i false right false c (nearAngularCenter north d) (euclideanPlane (r•z))

theorem nearAngularDensity_smooth (S:Space)(i right north:Bool)(c d r:ℝ):
    ContDiff ℝ ∞ (nearAngularDensity S i right north c d r):=
  (unitPhysicalQ_smooth S i false right false c (nearAngularCenter north d)).comp
    (euclideanPlane.contDiff.comp (contDiff_id.const_smul r))

/-- Interior patch away from the corner uses q_D=y q_A. -/
theorem nearAngularDensity_axis_factor (S:Space)(right north:Bool)(c d r:ℝ)(z:E₂):
    let e:=nearAngularAxisAffine north d
    let B:=euclideanPlane (e.equiv (r•z))
    nearAngularDensity S false right north c d r z=
      nearAngularNormal north d r z*axisPhysicalDensityProfile S north c B:=by
  let e:=nearAngularAxisAffine north d
  let B:=euclideanPlane (e.equiv (r•z))
  let p:=euclideanPlane (r•z)
  let y:=nearAngularNormal north d r z
  change nearAngularDensity S false right north c d r z=y*axisPhysicalDensityProfile S north c B
  have G:=nearAngularAxisAffine_coords north d r z
  have hb:B=(y,p.1):=Prod.ext G.1 G.2
  have E:unitPhysicalChart S false true right north c 0 (p.1,y)=
      nearAngularOrbitMap S false right north c d r z:=by
    unfold nearAngularOrbitMap
    rw [unitPhysicalChart_coords,unitPhysicalChart_coords]
    cases north <;> simp [nearAngularCenter,y,nearAngularNormal,p,euclideanPlane_apply]
    all_goals ring
  have H:=unitPhysicalQ_radius S false true right north c 0 (p.1,y)
  rw [unitPhysicalQ_axis,E] at H
  have H':nearAngularDensity S false right north c d r z=
      S.U (nearAngularOrbitMap S false right north c d r z)*
        S.V (nearAngularOrbitMap S false right north c d r z):=by
    change unitPhysicalQ S false false right false c (nearAngularCenter north d) p=
      S.U (unitPhysicalChart S false false right false c (nearAngularCenter north d) p)*
        S.V (unitPhysicalChart S false false right false c (nearAngularCenter north d) p)
    simpa only [flatRadialWeight,flatRadialFactorX,flatRadialFactorY,Bool.false_eq_true,ite_false,one_mul] using
      unitPhysicalQ_radius S false false right false c (nearAngularCenter north d) p
  rw [hb,H']
  simpa [flatRadialWeight,flatRadialFactorX,flatRadialFactorY] using H.symm

private theorem nearAngularCornerChart_eq (S:Space)(i right north baseRight:Bool)(c d r:ℝ)(z:E₂):
    let e:=nearAngularCornerAffine S i right north baseRight c d
    unitPhysicalChart S true true baseRight north 0 0 (euclideanPlane (e.equiv (r•z)))=
      nearAngularOrbitMap S i right north c d r z:=by
  let e:=nearAngularCornerAffine S i right north baseRight c d
  let X:=(nearAngularPhysicalMap S i right north c d r z) 0
  let y:=nearAngularNormal north d r z
  have H:=nearAngularCornerAffine_coords S i right north baseRight c d r z
  change unitPhysicalChart S true true baseRight north 0 0 (euclideanPlane (e.equiv (r•z)))=nearAngularOrbitMap S i right north c d r z
  rw [unitPhysicalChart_coords,euclideanPlane_apply,H.1,H.2,←nearAngularOrbitMap_eq]
  apply Prod.ext
  · change (if baseRight then Real.pi-(if baseRight then S.μ*Real.pi-X else X)/S.μ
      else (if baseRight then S.μ*Real.pi-X else X)/S.μ)=X/S.μ
    cases baseRight <;> simp
    all_goals field_simp [S.μ_pos.ne']
    all_goals ring
  · exact (nearAngularOrbitMap_angular S i right north c d r z).symm.trans
      (congrArg Prod.snd (nearAngularOrbitMap_eq S i right north c d r z).symm)

-- A direct chart calculation, including the horizon coordinate zero.
theorem nearAngularCornerAffine_horizon (S:Space)(right north:Bool)(c d r:ℝ)(z:E₂):
    ((nearAngularCornerAffine S true right north right c d).equiv (r•z)) 0=(r•z) 0:=by
  have H:=angularMeridianAffine_coords
    (if right then S.μ*Real.pi-nearAngularXCenter S true right c else nearAngularXCenter S true right c)
    d (if right then !(true&&right) else true&&right) (!north) false (r•z)
  cases right <;> simpa [nearAngularCornerAffine,nearAngularXCenter] using H.1

/-- The actual corner divided density supplies an interior disk
with the two genuine nonzero coordinate factors. -/
theorem nearAngularDensity_corner_interior_factor (S:Space)(right north baseRight:Bool)(c d r:ℝ)(z:E₂):
    let e:=nearAngularCornerAffine S false right north baseRight c d
    let B:=euclideanPlane (e.equiv (r•z))
    nearAngularDensity S false right north c d r z=
      B.1*nearAngularNormal north d r z*cornerPhysicalDensityProfile S baseRight north B:=by
  let e:=nearAngularCornerAffine S false right north baseRight c d
  let B:=euclideanPlane (e.equiv (r•z))
  change nearAngularDensity S false right north c d r z=B.1*nearAngularNormal north d r z*cornerPhysicalDensityProfile S baseRight north B
  have HB:=nearAngularCornerAffine_coords S false right north baseRight c d r z
  have H:=unitPhysicalQ_radius S true true baseRight north 0 0 B
  rw [unitPhysicalQ_corner,nearAngularCornerChart_eq S false right north baseRight c d r z] at H
  have H':nearAngularDensity S false right north c d r z=
      S.U (nearAngularOrbitMap S false right north c d r z)*
        S.V (nearAngularOrbitMap S false right north c d r z):=by
    simpa only [nearAngularDensity,nearAngularOrbitMap,flatRadialWeight,flatRadialFactorX,flatRadialFactorY,Bool.false_eq_true,ite_false,one_mul] using
      unitPhysicalQ_radius S false false right false c (nearAngularCenter north d) (euclideanPlane (r•z))
  have HB1:B.2=nearAngularNormal north d r z:=HB.2
  rw [H']
  simpa [flatRadialWeight,flatRadialFactorX,flatRadialFactorY,HB1] using H.symm

/-- Horizon patch uses q_D=y q_C, including the true lifted axis.
The common horizontal radial factor cancels at the numerator level. -/
theorem nearAngularDensity_corner_horizon_factor (S:Space)(right north:Bool)(c d r:ℝ)(z:E₂):
    let e:=nearAngularCornerAffine S true right north right c d
    let B:=euclideanPlane (e.equiv (r•z))
    nearAngularDensity S true right north c d r z=
      nearAngularNormal north d r z*cornerPhysicalDensityProfile S right north B:=by
  let e:=nearAngularCornerAffine S true right north right c d
  let B:=euclideanPlane (e.equiv (r•z))
  let P:=euclideanPlane (r•z)
  let y:=nearAngularNormal north d r z
  change nearAngularDensity S true right north c d r z=y*cornerPhysicalDensityProfile S right north B
  have HB0:B.1=P.1:=nearAngularCornerAffine_horizon S right north c d r z
  have HB1:B.2=y:=(nearAngularCornerAffine_coords S true right north right c d r z).2
  have E:=nearAngularCornerChart_eq S true right north right c d r z
  change unitPhysicalChart S true true right north 0 0 B=
    unitPhysicalChart S true false right false c (nearAngularCenter north d) P at E
  have Hx:unitPhysicalLapseFactor S true false right false c (nearAngularCenter north d) P=
      unitPhysicalLapseFactor S true true right north 0 0 B:=by
    unfold unitPhysicalLapseFactor
    simp only [ite_true,HB0,E]
  have Hy:unitPhysicalAxialFactor S true false right false c (nearAngularCenter north d) P=
      y*unitPhysicalAxialFactor S true true right north 0 0 B:=by
    have H0:=unitPhysicalAxialFactor_radius S true false right false c (nearAngularCenter north d) P
    have H1:=unitPhysicalAxialFactor_radius S true true right north 0 0 B
    rw [E] at H1
    simpa [flatRadialFactorY,HB1] using H0.trans H1.symm
  rw [←unitPhysicalQ_corner S right north 0 0 B]
  unfold nearAngularDensity unitPhysicalQ
  change unitPhysicalLapseFactor S true false right false c (nearAngularCenter north d) P*
    unitPhysicalAxialFactor S true false right false c (nearAngularCenter north d) P=_
  rw [Hx,Hy]
  ring

/-- A signed affine coordinate factor has the expected logarithmic
gradient bound on a point where its positive value is bounded below. -/
theorem signed_coordinate_log_grad_le (a:ℝ)(flip:Bool)(k:Fin 2){r:ℝ}(hr:0<r){z:E₂}
    (h:0<a+(if flip then -(r•z) k else (r•z) k)):
    ‖fderiv ℝ (fun x:E₂=>Real.log (a+(if flip then -(r•x) k else (r•x) k))) z‖≤
      r/(a+(if flip then -(r•z) k else (r•z) k)):=by
  let L: E₂ →L[ℝ]ℝ:=(if flip then -r else r) • EuclideanSpace.proj (𝕜:=ℝ) k
  let f:=fun x:E₂=>a+(if flip then -(r•x) k else (r•x) k)
  have E:f=fun x=>a+L x:=by
    funext x; cases flip <;> simp [L,f,PiLp.smul_apply,smul_eq_mul]
  have F:HasFDerivAt f L z:=by
    rw [E];exact L.hasFDerivAt.const_add _
  have hn:‖L‖≤r:=by
    apply ContinuousLinearMap.opNorm_le_bound _ hr.le
    intro x
    have H:|x k|≤‖x‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x k
    unfold L
    rw [smul_apply,norm_smul,Real.norm_eq_abs]
    cases flip <;> simp [abs_of_pos hr,Real.norm_eq_abs] <;> exact mul_le_mul_of_nonneg_left H hr.le
  change ‖fderiv ℝ (fun x=>Real.log (f x)) z‖≤_
  rw [(F.log h.ne').fderiv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr h.le)]
  exact (mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr h.le)).trans_eq (by ring)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end

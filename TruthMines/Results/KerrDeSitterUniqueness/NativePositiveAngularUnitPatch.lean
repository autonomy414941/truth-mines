/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveAngularLift
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatLiftGradientGeometry
import Mathlib.Tactic

/-! Actual unit balls for the two different positive-angular patch
geometries. The rescaling radius is the physical patch radius (which can
be four times another auxiliary radius). No oscillation or absorption
estimate is used. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem unitPhysicalAngularLog_actual_eq (S:Space)(i right:Bool)(c:ℝ){d r:ℝ}
    (hr:0<r){p:OrbitPlane}(hp:|p.2|≤r):
    unitPhysicalAngularLog S i right c d r p=
      Real.log (S.V (unitPhysicalChart S i false right false c d p)):=by
  rw [unitPhysicalAngularLog_eq S i right c hr hp]
  have H:unitPhysicalAxialFactor S i false right false c d p=
      S.V (unitPhysicalChart S i false right false c d p):=by
    simpa [flatRadialFactorY] using unitPhysicalAxialFactor_radius S i false right false c d p
  unfold unitPhysicalVLog
  rw [H]

private theorem scaled_coordinate_bound {n:ℕ}{r:ℝ}(hr:0<r)
    {z:EuclideanSpace ℝ (Fin n)}(hz:z∈ball 0 1)(i:Fin n):
    |(r•z) i|<r:=by
  have H:‖r•z‖<r:=by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr
  exact (show |(r•z) i|≤‖r•z‖ by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (r•z) i).trans_lt H

/-- Case I: a genuinely interior positive angular disk in physical
coordinates, rescaled by its own radius. -/
theorem unitPhysical_angular_unit_system2 (S:Space)(T:GlobalTwist S)
    {c d r:ℝ}(Yc:ℝ){η m:ℝ}(hr:0<r)(hc:r<c)(hc':c+r<S.μ*Real.pi)
    (hd:2*r<d)(hd':d+2*r<Real.pi)(hη:0<η)(hm:0<m)
    (hV:∀z∈ball (0:E₂) 1,m*Real.sqrt η≤
      S.V (unitPhysicalChart S false false false false c d (euclideanPlane (r•z)))):
    let A:=unitPhysicalChart S false false false false c d
    let q:=fun z:E₂=>unitPhysicalQ S false false false false c d (euclideanPlane (r•z))
    let w:=fun z:E₂=>unitPhysicalAngularLog S false false c d r (euclideanPlane (r•z))
    let ψ:=fun z:E₂=>unitPhysicalAngularTwist S T false false c d Yc η (euclideanPlane (r•z))
    let V:=fun z:E₂=>S.V (A (euclideanPlane (r•z)))
    let Q:=fun z:E₂=>r^2*(2*S.Λ*Real.exp (2*S.a (A (euclideanPlane (r•z)))))
    let Tk:=fun z:E₂=>r^2*twistEnergy S T (A (euclideanPlane (r•z)))
    ContDiff ℝ ∞ q ∧ ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ ψ ∧
    ∀z∈ball (0:E₂) 1,
      w z=Real.log (V z) ∧ AngularEuclideanSystem q w ψ Q Tk V η z ∧
      Tk z≤(4*m^4)⁻¹*angularEuclideanDot ψ ψ z:=by
  let A:=unitPhysicalChart S false false false false c d
  let q₀:=unitPhysicalQ S false false false false c d∘euclideanPlane
  let w₀:=unitPhysicalAngularLog S false false c d r∘euclideanPlane
  let ψ₀:=unitPhysicalAngularTwist S T false false c d Yc η∘euclideanPlane
  have qs:ContDiff ℝ ∞ q₀:=(unitPhysicalQ_smooth S false false false false c d).comp euclideanPlane.contDiff
  have ws:ContDiff ℝ ∞ w₀:=(unitPhysicalAngularLog_smooth S false false c hr hd hd').comp euclideanPlane.contDiff
  have ψs:ContDiff ℝ ∞ ψ₀:=(unitPhysicalAngularTwist_smooth S T false false c d Yc η).comp euclideanPlane.contDiff
  refine ⟨qs.comp (contDiff_id.const_smul r),ws.comp (contDiff_id.const_smul r),
    ψs.comp (contDiff_id.const_smul r),?_⟩
  intro z hz
  let p:=euclideanPlane (r•z)
  have h0:|p.1|<r:=scaled_coordinate_bound hr hz 0
  have h1:|p.2|<r:=scaled_coordinate_bound hr hz 1
  have hp:A p∈Exterior:=by
    unfold A;rw [unitPhysicalChart_coords]
    simp only [Bool.false_eq_true,ite_false]
    refine ⟨⟨div_pos (by linarith [(abs_lt.mp h0).1]) S.μ_pos,
      (div_lt_iff₀ S.μ_pos).2 (by linarith [(abs_lt.mp h0).2])⟩,
      ⟨by linarith [(abs_lt.mp h1).1],by linarith [(abs_lt.mp h1).2]⟩⟩
  have H:=unitPhysical_angular_system2 S T c Yc hr hd hd' hη
    (z:=r•z) hp h1
  have Hs:=angularEuclideanSystem_scale qs ws ψs H
  refine ⟨unitPhysicalAngularLog_actual_eq S false false c hr h1.le,Hs,?_⟩
  exact Hs.energy_le hm hη (hV z hz)

/-- Case H: a genuine unweighted three-dimensional ball at either
horizon. The zero radial coordinate is included by the prior continuous
equation, not by evaluating a singular radial quotient there. -/
theorem unitPhysical_angular_unit_system3 (S:Space)(T:GlobalTwist S)(right:Bool)
    {d r:ℝ}(Yc:ℝ){η m:ℝ}(hr:0<r)(hrx:r<S.μ*Real.pi)
    (hd:2*r<d)(hd':d+2*r<Real.pi)(hη:0<η)(hm:0<m)
    (hV:∀z∈ball (0:E₃) 1,m*Real.sqrt η≤
      S.V (unitPhysicalChart S true false right false 0 d (radialPoint (r•z)))):
    let A:=unitPhysicalChart S true false right false 0 d
    let q:=fun z:E₃=>unitPhysicalQ S true false right false 0 d (radialPoint (r•z))
    let w:=fun z:E₃=>unitPhysicalAngularLog S true right 0 d r (radialPoint (r•z))
    let ψ:=fun z:E₃=>unitPhysicalAngularTwist S T true right 0 d Yc η (radialPoint (r•z))
    let V:=fun z:E₃=>S.V (A (radialPoint (r•z)))
    let Q:=fun z:E₃=>r^2*(2*S.Λ*Real.exp (2*S.a (A (radialPoint (r•z)))))
    let Tk:=fun z:E₃=>r^2*twistEnergy S T (A (radialPoint (r•z)))
    ContDiff ℝ ∞ q ∧ ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ ψ ∧
    ∀z∈ball (0:E₃) 1,
      w z=Real.log (V z) ∧ AngularEuclideanSystem q w ψ Q Tk V η z ∧
      Tk z≤(4*m^4)⁻¹*angularEuclideanDot ψ ψ z:=by
  let A:=unitPhysicalChart S true false right false 0 d
  let q:=unitPhysicalQ S true false right false 0 d
  have qe(x y:ℝ):q (-x,y)=q (x,y):=by
    unfold q
    rw [unitPhysicalQ_horizon,unitPhysicalQ_horizon]
    exact horizonDensityProfile_even S right x (d+y)
  have qs:=lift3_smooth (unitPhysicalQ_smooth S true false right false 0 d) qe
  have ws:=lift3_smooth (unitPhysicalAngularLog_smooth S true right 0 hr hd hd')
    (unitPhysicalAngularLog_even S right 0 d r)
  have ψs:=lift3_smooth (unitPhysicalAngularTwist_smooth S T true right 0 d Yc η)
    (unitPhysicalAngularTwist_even S T right 0 d Yc η)
  refine ⟨qs.comp (contDiff_id.const_smul r),ws.comp (contDiff_id.const_smul r),
    ψs.comp (contDiff_id.const_smul r),?_⟩
  intro z hz
  have hn:‖r•z‖<r:=by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr
  let p:=radialPoint (r•z)
  have H0:‖microscopicEuclidean p‖=‖r•z‖:=by
    rw [←radialSignedFlatProjection3_eq,radialSignedFlatProjection3_norm]
  have h0:|p.1|<r:=by
    have H:=microscopic_coordinate_abs_le (microscopicEuclidean p) (0:Fin 2)
    exact (show |p.1|≤‖microscopicEuclidean p‖ from H).trans_lt (H0.trans_lt hn)
  have h1:|p.2|<r:=scaled_coordinate_bound hr hz 2
  -- The box bound is strict at the exterior of the lifted unit ball.
  have hX:p.1≤r:=(abs_lt.mp h0).2.le
  have hY:p.2∈Icc (-r) r:=⟨(abs_lt.mp h1).1.le,(abs_lt.mp h1).2.le⟩
  have H':=unitPhysical_angular_system3 S T right Yc hr hd hd' hη hr hrx (r•z) hX hY
  have Hs:=angularEuclideanSystem_scale qs ws ψs H'
  refine ⟨unitPhysicalAngularLog_actual_eq S true right 0 hr h1.le,Hs,?_⟩
  exact Hs.energy_le hm hη (hV z hz)


theorem AngularEuclideanSystem.near_energy_le {n:ℕ}{q w ψ Q Tk V:EuclideanSpace ℝ (Fin n)→ℝ}
    {d m:ℝ}{z:EuclideanSpace ℝ (Fin n)}
    (H:AngularEuclideanSystem q w ψ Q Tk V (d^2) z)
    (hm:0<m)(hd:0<d)(hV:m*d≤V z):
    Tk z≤(4*m^4)⁻¹*angularEuclideanDot ψ ψ z:=
  H.energy_le hm (sq_pos_of_pos hd) (by simpa [Real.sqrt_sq hd.le] using hV)

theorem AngularEuclideanSystem.away_energy_le {n:ℕ}{q w ψ Q Tk V:EuclideanSpace ℝ (Fin n)→ℝ}
    {m:ℝ}{z:EuclideanSpace ℝ (Fin n)}
    (H:AngularEuclideanSystem q w ψ Q Tk V 1 z)
    (hm:0<m)(hV:m≤V z):
    Tk z≤(4*m^4)⁻¹*angularEuclideanDot ψ ψ z:=
  H.energy_le hm zero_lt_one (by simpa using hV)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end

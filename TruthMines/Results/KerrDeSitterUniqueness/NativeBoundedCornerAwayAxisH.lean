/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisOpenAxisSourceBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerAxisTransport
import Mathlib.Tactic

/-! # Actual bounded corner square source away from the axis

For bounded positive logarithmic time and an angle bounded away
from both edges, the actual physical corner image has positive
uniform distance from the two horizons and both axes. The true
square source transforms by the already verified squared radial
Jacobian. No near-edge or unbounded-time estimate is asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The genuine corner coercive square density is uniformly bounded
on a fixed bounded logarithmic wedge at positive angular distance
from both edges. All physical comparisons retain the two inward
horizon and axis signs. -/
theorem fixedSpin_boundedCorner_awayAxis_H_bounds {Λ J A r0 δ B L:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/3)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hL:0≤L):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A → S.horizonAreaRight≤A → r0≤S.μ*Real.pi/2 →
      ∀left north:Bool,(∀p∈relativeAxisCollar north δ,|nativeAxisNormalizedTwist S T north p|≤B)→
      ∀z:E₂,z 0∈Icc 0 L→z 1∈Icc (Real.pi/12) (Real.pi/3)→
      0≤logCornerAxisSquareDensity S T left north r0 B z∧
      logCornerAxisSquareDensity S T left north r0 B z≤C:=by
  let R:=r0*Real.exp (-L)
  let m:=min (R/2) (R*Real.sin (Real.pi/12))
  have hR:0<R:=mul_pos hr (Real.exp_pos _)
  have hRle:R≤r0:=by
    dsimp [R]
    simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)) hr.le
  have hsin:0<Real.sin (Real.pi/12):=Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (by linarith [Real.pi_pos])
  have hm:0<m:=lt_min (by positivity) (mul_pos hR hsin)
  have hmR:m≤R/2:=min_le_left _ _
  have hmr:m≤r0/2:=hmR.trans (by linarith)
  have hmπ:m<Real.pi/2:=by linarith [Real.pi_pos]
  obtain ⟨K,hK,HK⟩:=fixedSpin_awayAxis_openAxis_source_bound (A:=A) hΛ hJ hm hmπ hB
  refine ⟨r0^2*K,by positivity,?_⟩
  intro S T hS hT hLe hRi hrx left north hb z ht hθ
  let q:=euclideanPlane z
  let r:=logCornerRadius r0 q
  let X:=logCornerX r0 q
  let Y:=logCornerY r0 q
  let w:=logCornerPhysicalMap S left north r0 z
  let p:=physicalTargetPoint S w
  have hq0:q.1∈Icc 0 L:=ht
  have hq1:q.2∈Icc (Real.pi/12) (Real.pi/3):=hθ
  have hrp:0<r:=logCornerRadius_pos hr q
  have hrL:R≤r:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hq0.2])) hr.le
  have hrU:r≤r0:=logCornerRadius_le hr.le hq0.1
  have hθ0:0≤q.2:=by linarith [hq1.1,Real.pi_pos]
  have hc:1/2≤Real.cos q.2:=by
    have H:=Real.cos_le_cos_of_nonneg_of_le_pi hθ0
      (show Real.pi/3≤Real.pi by linarith [Real.pi_pos]) hq1.2
    rwa [Real.cos_pi_div_three] at H
  have hs:Real.sin (Real.pi/12)≤Real.sin q.2:=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (hq1.2.trans (by linarith [Real.pi_pos])) hq1.1
  have hX0:m≤X:=by
    change m≤r*Real.cos q.2
    calc
      _≤R/2:=hmR
      _≤r*(1/2):=by linarith
      _≤_:=mul_le_mul_of_nonneg_left hc hrp.le
  have hY0:m≤Y:=by
    change m≤r*Real.sin q.2
    calc
      _≤R*Real.sin (Real.pi/12):=min_le_right _ _
      _≤r*Real.sin (Real.pi/12):=mul_le_mul_of_nonneg_right hrL hsin.le
      _≤_:=mul_le_mul_of_nonneg_left hs hrp.le
  have hX1:X≤r0:=(show X≤r from by
    change r*Real.cos q.2≤r
    simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one q.2) hrp.le).trans hrU
  have hY1:Y≤r0:=(show Y≤r from by
    change r*Real.sin q.2≤r
    simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one q.2) hrp.le).trans hrU
  have hCoord:=logCornerPhysicalMap_coords S left north r0 z
  have hx:w 0∈Icc m (S.μ*Real.pi-m):=by
    change logCornerPhysicalMap S left north r0 z 0∈_
    rw [hCoord.1]
    cases left <;> simp only [logCornerSide,logCornerSign,Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> linarith only [hX0,hX1,hmr,hrx,hr]
  have hy:w 1∈Icc m (Real.pi-m):=by
    change logCornerPhysicalMap S left north r0 z 1∈_
    rw [hCoord.2]
    cases north <;> simp only [logCornerSide,logCornerSign,Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> linarith only [hY0,hY1,hmr,hry,hr,Real.pi_pos]
  have hYcollar:p.2∈Icc (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ):=by
    change logCornerPhysicalMap S left north r0 z 1∈_
    rw [hCoord.2]
    cases north <;> simp only [relativeAxisCollarLower,relativeAxisCollarUpper,logCornerSide,
      logCornerSign,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;>
      linarith only [hY0,hY1,hm,hrδ]
  have hpX:p.1∈Icc 0 Real.pi:=by
    change w 0/S.μ∈_
    exact ⟨div_nonneg (hm.le.trans hx.1) S.μ_pos.le,
      (div_le_iff₀ S.μ_pos).2 (by linarith [hx.2])⟩
  have hpCollar:p∈relativeAxisCollar north δ:=⟨hpX,hYcollar⟩
  have hbP:|nativeAxisNormalizedTwist S T north p|≤B:=hb p hpCollar
  have hpW:p∈nativeOpenAxisWindow S north δ m (S.μ*Real.pi-m):=
    ⟨⟨(div_le_div_iff_of_pos_right S.μ_pos).mpr hx.1,
      (div_le_div_iff_of_pos_right S.μ_pos).mpr hx.2⟩,hYcollar⟩
  have hMap:logCornerMap S.μ left north r0 q∈nativeOpenAxisWindow S north δ m (S.μ*Real.pi-m):=by
    rw [←logCornerPhysicalMap_target]
    exact hpW
  have hScale:=logCornerAxisSquareDensity_eq S T left north hr hm
    (sub_lt_self _ hm) hδ hδπ (B:=B) hMap
  change logCornerAxisSquareDensity S T left north r0 B z=
    r^2*nativeOpenAxisSquareDensity S T north B p at hScale
  obtain ⟨hP0,hP1⟩:=HK S T hS hT hLe hRi north w hx hy hbP
  rw [hScale]
  exact ⟨mul_nonneg (sq_nonneg _) hP0,
    mul_le_mul (pow_le_pow_left₀ hrp.le hrU 2) hP1 hP0 (sq_nonneg _)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearAngularPatchMoments
import Mathlib.Tactic

/-! # Exact near-axis value inputs for the rescaled angular system

The existing sine comparison and quartic twist estimate give the
actual lower axial radius, bounded centered axial logarithm and small
twist value throughout each admitted unit meridian. These estimates
transfer to the true lifted unit ball. No gradient absorption is used. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem nearAngularOrbitMap_closed (S:Space)(i right north:Bool){c d r:ℝ}
    (hd:0<d)(hdπ:2*d<Real.pi)(hr:0<r)(hrd:r≤d/8)
    (hH:i=true → r<S.μ*Real.pi)(hI:i=false → r<c ∧ c+r<S.μ*Real.pi)
    {z:E₂}(hz:z∈nearAngularUnitMeridian i):
    nearAngularOrbitMap S i right north c d r z∈Icc 0 Real.pi×ˢIcc 0 Real.pi:=by
  rw [←nearAngularOrbitMap_eq]
  have H:=nearAngularPhysicalMap_rectangle S i right north hd hdπ hr hrd hH hI hz
  change ((nearAngularPhysicalMap S i right north c d r z) 0/S.μ,
    (nearAngularPhysicalMap S i right north c d r z) 1)∈_
  exact ⟨⟨div_nonneg H.1.1 S.μ_pos.le,(div_le_iff₀ S.μ_pos).2 (by simpa [mul_comm] using H.1.2)⟩,H.2.1⟩

theorem nearAngularLog_actual (S:Space)(i right north:Bool)(c d:ℝ){r:ℝ}
    (hr:0<r){z:E₂}(hz:z∈nearAngularUnitMeridian i):
    unitPhysicalAngularLog S i right c (nearAngularCenter north d) r (euclideanPlane (r•z))=
      Real.log (S.V (nearAngularOrbitMap S i right north c d r z)):=by
  apply unitPhysicalAngularLog_actual_eq S i right c hr
  have hn:‖r•z‖<r:=by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz.1) hr
  exact (show |(r•z) 1|≤‖r•z‖ by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (r•z) (1:Fin 2)).trans hn.le

/-- The actual radius comparison and small relative twist value are
uniform in both longitudinal cases and in the chosen angular side. -/
theorem fixedSpin_nearAngular_value_bounds {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃m>0,∃M≥0,∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ → T.J=J →
      S.horizonAreaLeft≤A → S.horizonAreaRight≤A → ∀i right north:Bool,∀c d r:ℝ,
      0<d → 2*d≤min δ (1/4) → 0<r → r≤d/8 →
      (i=true → r<S.μ*Real.pi) → (i=false → r<c ∧ c+r<S.μ*Real.pi) →
      ∀z∈nearAngularUnitMeridian i,
      let p:=nearAngularOrbitMap S i right north c d r z
      let w:=unitPhysicalAngularLog S i right c (nearAngularCenter north d) r (euclideanPlane (r•z))
      let ψ:=unitPhysicalAngularTwist S T i right c (nearAngularCenter north d)
        (relativeAxisTwistValue T north) (d^2) (euclideanPlane (r•z))
      m*d≤S.V p ∧ |w-Real.log d|≤M ∧ |ψ|≤C*d^2:=by
  obtain ⟨K,hK,HK⟩:=fixedSpin_axial_radius_sine_compare (A:=A) hΛ hJ hδ hδπ
  obtain ⟨B,hB,HB⟩:=fixedSpin_native_quartic_twist_sine_collar (A:=A) hΛ hJ hδ hδπ
  let m:=Real.exp (-K)/Real.pi
  let b:=2*Real.exp K
  let M:=|Real.log m|+|Real.log b|
  have hm:0<m:=by dsimp [m];positivity
  have hb:0<b:=by dsimp [b];positivity
  refine ⟨m,hm,M,by dsimp [M];positivity,16*B,by positivity,?_⟩
  intro S T hS hT hL hR i right north c d r hd hsmall hr hrd hH hI z hz p w ψ
  have hdπ:2*d<Real.pi/2:=(hsmall.trans (min_le_left _ _)).trans_lt hδπ
  have H:=nearAngularNormal_bounds hd hr hrd north hz.1
  let y:=nearAngularNormal north d r z
  have hy:0<y:=lt_of_lt_of_le (by positivity : 0<d/2) H.1
  have hyπ:y<Real.pi/2:=H.2.trans_lt hdπ
  have hp:=nearAngularOrbitMap_closed S i right north hd (by linarith) hr hrd hH hI hz
  have hsin:Real.sin p.2=Real.sin y:=by
    change Real.sin (nearAngularOrbitMap S i right north c d r z).2=Real.sin y
    rw [nearAngularOrbitMap_angular]
    cases north <;> simp [y,Real.sin_pi_sub]
  have hlo:d/Real.pi≤Real.sin y:=by
    have HH:=Real.mul_le_sin hy.le hyπ.le
    calc _≤(2/Real.pi)*y:=by
          apply (div_le_iff₀ Real.pi_pos).2
          have E:(2/Real.pi*y)*Real.pi=2*y:=by field_simp
          rw [E]; linarith [H.1]
        _≤_:=HH
  have hhi:Real.sin y≤2*d:=(Real.sin_le hy.le).trans H.2
  obtain ⟨hVlo,hVhi⟩:=HK S T hS hT hL hR p hp
  rw [hsin] at hVlo hVhi
  have hl:m*d≤S.V p:=calc
    _=Real.exp (-K)*(d/Real.pi):=by unfold m;ring
    _≤_:= (mul_le_mul_of_nonneg_left hlo (Real.exp_nonneg _)).trans hVlo
  have hu:S.V p≤b*d:=hVhi.trans (by
    calc Real.exp K*Real.sin y≤Real.exp K*(2*d):=
          mul_le_mul_of_nonneg_left hhi (Real.exp_nonneg _)
         _=_:=by unfold b;ring)
  have hVp:0<S.V p:=(mul_pos hm hd).trans_le hl
  have hlog:w-Real.log d=Real.log (S.V p/d):=by
    change unitPhysicalAngularLog S i right c (nearAngularCenter north d) r (euclideanPlane (r•z))-
      Real.log d=_
    rw [nearAngularLog_actual S i right north c d hr hz,Real.log_div hVp.ne' hd.ne']
  have hLogLo:Real.log m≤Real.log (S.V p/d):=
    Real.log_le_log hm ((le_div_iff₀ hd).2 hl)
  have hLogHi:Real.log (S.V p/d)≤Real.log b:=
    Real.log_le_log (div_pos hVp hd) ((div_le_iff₀ hd).2 hu)
  have hcol:p∈relativeAxisCollar north δ:=by
    refine ⟨hp.1,?_⟩
    change (nearAngularOrbitMap S i right north c d r z).2∈_
    rw [nearAngularOrbitMap_angular]
    have hδy:y≤δ:=H.2.trans (hsmall.trans (min_le_left _ _))
    cases north
    · exact ⟨by simp [relativeAxisCollarLower];linarith,by simp [relativeAxisCollarUpper];linarith⟩
    · exact ⟨hy.le,hδy⟩
  have hT:=HB S T hS hT hL hR north p hcol
  rw [hsin] at hT
  have hψ:|ψ|≤(16*B)*d^2:=by
    change |(T.Y p-relativeAxisTwistValue T north)/d^2|≤_
    rw [abs_div,abs_of_nonneg (sq_nonneg d)]
    apply (div_le_iff₀ (sq_pos_of_pos hd)).2
    calc _≤B*(Real.sin y)^4:=hT
         _≤B*(2*d)^4:=mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hy.le (by linarith)) hhi _) hB
         _=_:=by ring
  refine ⟨hl,?_,hψ⟩
  rw [hlog,abs_le]
  constructor
  · have H:=neg_abs_le (Real.log m)
    unfold M; linarith [abs_nonneg (Real.log b)]
  · unfold M; linarith [le_abs_self (Real.log b),abs_nonneg (Real.log m)]

theorem nearAngularCenter_margins (north:Bool){d r:ℝ}
    (_hd:0<d)(hd8:d≤1/8)(hr:0<r)(hrd:r≤d/8):
    2*r<nearAngularCenter north d ∧ nearAngularCenter north d+2*r<Real.pi:=by
  cases north <;> simp [nearAngularCenter] <;> constructor <;> linarith [Real.pi_gt_three]

/-- The true radial point commutes with positive physical dilation,
and the unscaled meridian point of a unit ball is in its half disk. -/
theorem nearAngular_radial_projection {r:ℝ}(hr:0<r){z:E₃}(hz:z∈ball 0 1):
    let p:=radialSignedFlatProjection 0 z
    p∈nearAngularUnitMeridian true  ∧
      radialPoint (r•z)=euclideanPlane (r•p):=by
  let p:=radialSignedFlatProjection 0 z
  have hN:‖p‖=‖z‖:=radialSignedFlatProjection3_norm z
  refine ⟨⟨mem_ball_zero_iff.mpr (hN.trans_lt (mem_ball_zero_iff.mp hz)),
    fun _=>radialSignedFlatProjection3_nonneg z⟩,?_⟩
  rw [radialSignedFlatProjection3_eq]
  apply Prod.ext
  · change ‖radialProj (r•z)‖=r*‖radialProj z‖
    rw [map_smul,norm_smul,Real.norm_of_nonneg hr.le]
  · rfl

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end

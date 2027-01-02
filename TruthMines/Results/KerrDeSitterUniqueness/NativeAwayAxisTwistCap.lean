/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisFirstJet
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisFirstJet
import Mathlib.Tactic

/-! # Away-axis part of the uniform twist energy estimate

The existing fixed-spin physical first jet and axial floor are sufficient
on the entire closed away-axis band, including the horizons. No new
local elliptic estimate or upper bound for the physical modulus is used. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem nativePhysicalTwistEnergy_eq (S:Space)(T:GlobalTwist S)(z:E₂):
    twistEnergy S T (physicalTargetPoint S z)=
      ‖fderiv ℝ (physicalTargetScalar S T.Y) z‖^2/
        (4*(S.V (physicalTargetPoint S z))^4):=by
  have H:‖fderiv ℝ (physicalTargetScalar S T.Y) z‖^2=gradSq (physicalTargetScalar S T.Y) z:=
    gradientMagnitude_sq_eq_gradSq _ _
  rw [H,physical_scalar_gradSq_eq S (z:=z) (T.smooth.differentiable (by simp) _)]
  rfl

private theorem sin_awayAxis_lower {δ y:ℝ}(hδ:0<δ)(hδ':δ<Real.pi/2)
    (hy:y∈Icc δ (Real.pi-δ)):Real.sin δ≤Real.sin y:=by
  by_cases h:y≤Real.pi/2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h hy.1
  · rw [←Real.sin_pi_sub y]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith [hy.2])

/-- A uniform constant for the genuine physical twist energy, with
the same sine-square factor as the later near-axis estimate. -/
theorem fixedSpin_awayAxis_physical_twistEnergy_bound {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀z:E₂,z 0∈Icc 0 (S.μ*Real.pi)→z 1∈Icc δ (Real.pi-δ)→
      0≤twistEnergy S T (physicalTargetPoint S z) ∧
      twistEnergy S T (physicalTargetPoint S z)≤C*(Real.sin (z 1))^2:=by
  obtain ⟨K,hK,HK⟩:=fixedSpin_awayAxis_physical_firstJet_bounds (A:=A) hΛ hJ hδ hδ'
  obtain ⟨m,hm,HM⟩:=fixedSpin_awayAxis_X_floor (A:=A) hΛ hJ hδ hδ'
  have hs:0<Real.sin δ:=Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  let C:=K/(4*m^2)/(Real.sin δ)^2
  have hC:0≤C:=by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro S T hS hT hL hR z hz0 hz1
  let p:=physicalTargetPoint S z
  have hp:p∈Icc 0 Real.pi×ˢIcc δ (Real.pi-δ):=by
    change (z 0/S.μ,z 1)∈_
    exact ⟨⟨div_nonneg hz0.1 S.μ_pos.le,(div_le_iff₀ S.μ_pos).2
      (by linarith [hz0.2])⟩,hz1⟩
  have hV:=HM S T hS hT hL hR p hp
  have hV4:m^2≤(S.V p)^4:=by
    have H:=pow_le_pow_left₀ hm.le hV 2
    convert H using 1; ring
  have hVpos:0<4*(S.V p)^4:=lt_of_lt_of_le (by positivity : 0<4*m^2)
    (mul_le_mul_of_nonneg_left hV4 (by norm_num))
  have hN:‖fderiv ℝ (physicalTargetScalar S T.Y) z‖^2≤K:=
    (HK S T hS hT hL hR z hz0 hz1).2.2
  rw [nativePhysicalTwistEnergy_eq]
  change 0≤‖fderiv ℝ (physicalTargetScalar S T.Y) z‖^2/(4*(S.V p)^4) ∧
    ‖fderiv ℝ (physicalTargetScalar S T.Y) z‖^2/(4*(S.V p)^4)≤C*(Real.sin (z 1))^2
  have ht:‖fderiv ℝ (physicalTargetScalar S T.Y) z‖^2/(4*(S.V p)^4)≤K/(4*m^2):=
    (div_le_div_of_nonneg_right hN hVpos.le).trans
      (div_le_div_of_nonneg_left hK (by positivity) (mul_le_mul_of_nonneg_left hV4 (by norm_num)))
  have hsin:=pow_le_pow_left₀ hs.le (sin_awayAxis_lower hδ hδ' hz1) 2
  refine ⟨div_nonneg (sq_nonneg _) hVpos.le,ht.trans ?_⟩
  calc
    _=C*(Real.sin δ)^2:=by unfold C;field_simp [hs.ne']
    _≤C*(Real.sin (z 1))^2:=mul_le_mul_of_nonneg_left hsin hC

/-- The same actual estimate on the original frozen orbit rectangle. -/
theorem fixedSpin_awayAxis_twistEnergy_bound {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p∈Icc 0 Real.pi×ˢIcc δ (Real.pi-δ),
      0≤twistEnergy S T p ∧ twistEnergy S T p≤C*(Real.sin p.2)^2:=by
  obtain ⟨C,hC,H⟩:=fixedSpin_awayAxis_physical_twistEnergy_bound (A:=A) hΛ hJ hδ hδ'
  refine ⟨C,hC,?_⟩
  intro S T hS hT hL hR p hp
  let z:=microscopicEuclidean (S.μ*p.1,p.2)
  have e:physicalTargetPoint S z=p:=by
    ext
    · change S.μ*p.1/S.μ=p.1
      field_simp [S.μ_pos.ne']
    · rfl
  have hx:z 0∈Icc 0 (S.μ*Real.pi):=
    ⟨mul_nonneg S.μ_pos.le hp.1.1,mul_le_mul_of_nonneg_left hp.1.2 S.μ_pos.le⟩
  have H':=H S T hS hT hL hR z hx hp.2
  rw [e] at H'
  exact H'

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end

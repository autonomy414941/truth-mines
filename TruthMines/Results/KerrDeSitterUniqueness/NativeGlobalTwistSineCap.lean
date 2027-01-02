/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualNearAngularD
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisTwistCap
import Mathlib.Tactic

/-! # Actual Theorem D global sine cap

The verified adaptive cover maps each positive near-axis point into
a true quarter half patch with d/(R/4)<=512. Its kinetic estimate
therefore has the physical d² scale. The independent away-axis cap
and the actual zero axial-radius boundary values cover the full closed
orbit rectangle. The literal regular twist rates also give the
physical conformal first-derivative bound.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem near_scaled_kinetic_bound {d R K T:ℝ}(hd:0<d)(hR:0<R)(hK:0≤K)
    (hRatio:d/(R/4)≤512)(hScaled:(R/4)^2*T≤K*d^4):
    T≤K*512^2*d^2:=by
  have hr:0<R/4:=by positivity
  have H:0≤(512:ℝ)*(R/4):=by positivity
  have hD:d≤512*(R/4):=(div_le_iff₀ hr).1 hRatio
  have hSq:=pow_le_pow_left₀ hd.le hD 2
  have hBound:(R/4)^2*T≤(R/4)^2*(K*512^2*d^2):=by
    refine hScaled.trans ?_
    calc
      _=(K*d^2)*d^2:=by ring
      _≤(K*d^2)*(512*(R/4))^2:=mul_le_mul_of_nonneg_left hSq (by positivity)
      _=_:=by ring
  exact le_of_mul_le_mul_left hBound (sq_pos_of_pos hr)

theorem fixedSpin_global_twistEnergy_sine_bound {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p∈Icc 0 Real.pi×ˢIcc 0 Real.pi,
        0≤twistEnergy S T p ∧ twistEnergy S T p≤C*(Real.sin p.2)^2:=by
  obtain ⟨dmax,hdmax,hdmaxcap,K,hK,L4,hL4,H⟩:=
    fixedSpin_nearAngular_D_local (A:=A) hΛ hJ hδ hδπ
  obtain ⟨δ',hδ',hδ'd,hδ'8,hcover⟩:=fixedSpin_nearAngular_adaptive_cover hΛ hJ hdmax
  have hδ'π:δ'<Real.pi/2:=by linarith [Real.pi_gt_three]
  obtain ⟨Ca,hCa,Ha⟩:=fixedSpin_awayAxis_twistEnergy_bound (A:=A) hΛ hJ hδ' hδ'π
  let Cn:=K*512^2*Real.pi^2
  have hCn:0≤Cn:=by dsimp[Cn];positivity
  let C:=max Ca Cn
  have hC:0≤C:=hCa.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro S T hS hT hL hR p hp
  have hnonneg:0≤twistEnergy S T p:=by rw [compactness_twist_energy];positivity
  refine ⟨hnonneg,?_⟩
  have hNear(north:Bool)(hd:0<nearAngularInwardDistance north p)
      (hds:nearAngularInwardDistance north p≤δ'):
      twistEnergy S T p≤Cn*(Real.sin p.2)^2:=by
    let d:=nearAngularInwardDistance north p
    have hdmax':d≤dmax:=hds.trans hδ'd
    have hnear:twistEnergy S T p≤K*512^2*d^2:=by
      have HC:=hcover S T hS hT p north hp hd hds
      rcases HC with ⟨c,R,hc,hRdef,hR0,hRd,hI,hI',hratio,hpoint⟩ | ⟨right,R,hRdef,hR0,hRwidth,hratio,heval,hpoint⟩
      · have HL:=H S T hS hT hL hR false false north c d R hd hdmax' hR0 hRd
          (fun h=>by cases h) (fun _=>⟨rfl,hI,hI'⟩)
        have HB:=HL.1 0 (mem_closedBall_self (by norm_num)) (fun h=>by cases h)
        rw [hpoint] at HB
        exact near_scaled_kinetic_bound hd hR0 hK hratio HB.2
      · have HL:=H S T hS hT hL hR true right north 0 d R hd hdmax' hR0
          (by rw [hRdef]) (fun _=>⟨rfl,hRwidth⟩) (fun h=>by cases h)
        let z:=radialSignedFlatProjection 0 (nearAngularHorizonEval S right p (R/4))
        have hz:z∈closedBall (0:LocalDisk.Plane) (1/2):=by
          rw [mem_closedBall_zero_iff]
          change ‖radialSignedFlatProjection 0 (nearAngularHorizonEval S right p (R/4))‖≤_
          rw [radialSignedFlatProjection3_norm]
          exact mem_closedBall_zero_iff.mp heval
        have hz0:0≤z 0:=radialSignedFlatProjection3_nonneg _
        have HB:=HL.1 z hz (fun _=>hz0)
        rw [hpoint] at HB
        exact near_scaled_kinetic_bound hd hR0 hK hratio HB.2
    have hdp:d≤Real.pi/2:=hds.trans hδ'π.le
    have hSine:Real.sin d=Real.sin p.2:=by
      dsimp[d,nearAngularInwardDistance]
      cases north <;> simp [Real.sin_pi_sub]
    have hsin0:0≤Real.sin d:=Real.sin_nonneg_of_nonneg_of_le_pi hd.le (by linarith [Real.pi_pos])
    have Hs:=mul_le_mul_of_nonneg_left (Real.mul_le_sin hd.le hdp) Real.pi_pos.le
    have E:Real.pi*(2/Real.pi*d)=2*d:=by field_simp [Real.pi_ne_zero]
    rw [E] at Hs
    have HD:d≤Real.pi*Real.sin d:=by linarith only [Hs,hd]
    have Hsq:=pow_le_pow_left₀ hd.le HD 2
    refine hnear.trans ((mul_le_mul_of_nonneg_left Hsq (by positivity)).trans_eq ?_)
    rw [hSine]
    dsimp[Cn];ring
  by_cases haxis:Real.sin p.2=0
  · have hV0:S.V p=0:=by simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,haxis]
    simp [twistEnergy,hV0,haxis]
  by_cases hlo:p.2<δ'
  · have hd:0<nearAngularInwardDistance true p:=by
      change 0<p.2
      by_contra! H0
      have E:p.2=0:=le_antisymm H0 hp.2.1
      exact haxis (by simp [E])
    have Hn:=hNear true hd hlo.le
    exact Hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  by_cases hhi:Real.pi-δ'<p.2
  · have hd:0<nearAngularInwardDistance false p:=by
      change 0<Real.pi-p.2
      by_contra! H0
      have E:p.2=Real.pi:=by linarith [hp.2.2]
      exact haxis (by simp [E])
    have Hn:=hNear false hd (by change Real.pi-p.2≤δ';linarith)
    exact Hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have Haway:=Ha S T hS hT hL hR p ⟨hp.1,le_of_not_gt hlo,le_of_not_gt hhi⟩
  exact Haway.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

/-- Equality of the actual conformal derivative square with the
kinetic density times the fourth axial radius, including V=0.
The regular twist rates, not division by the vanishing axis radius,
justify the boundary identity. -/
theorem conformal_twistEnergy_identity (S:Space)(T:GlobalTwist S)(p:OrbitPlane):
    conformalDot S.μ T.Y T.Y p=4*(S.V p)^4*twistEnergy S T p:=by
  change S.μ⁻¹^2*(orbD 0 T.Y p*orbD 0 T.Y p)+orbD 1 T.Y p*orbD 1 T.Y p=_
  rw [(compactness_twist_rates S T p).1,(compactness_twist_rates S T p).2,
    compactness_twist_energy]
  field_simp [S.μ_pos.ne'];ring

theorem fixedSpin_global_twistGradient_sine_cube {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p∈Icc 0 Real.pi×ˢIcc 0 Real.pi,
        0≤conformalDot S.μ T.Y T.Y p ∧
        conformalDot S.μ T.Y T.Y p≤C^2*(Real.sin p.2)^6 ∧
        Real.sqrt (conformalDot S.μ T.Y T.Y p)≤C*(Real.sin p.2)^3:=by
  obtain ⟨K,hK,H⟩:=fixedSpin_global_twistEnergy_sine_bound (A:=A) hΛ hJ hδ hδπ
  obtain ⟨V,hV,HV⟩:=fixedSpin_axial_square_sine_compare (A:=A) hΛ hJ hδ hδπ
  let C:=2*V*Real.sqrt K
  have hC:0≤C:=by dsimp[C];positivity
  refine ⟨C,hC,?_⟩
  intro S T hS hT hL hR p hp
  have H1:=H S T hS hT hL hR p hp
  have H2:=(HV S T hS hT hL hR p hp).2
  have hsin:0≤Real.sin p.2:=Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2
  have H4:(S.V p)^4≤V^2*(Real.sin p.2)^4:=by
    have h:=pow_le_pow_left₀ (sq_nonneg _) H2 2
    convert h using 1 <;> ring
  have h0:0≤conformalDot S.μ T.Y T.Y p:=by
    rw [conformal_twistEnergy_identity]
    exact mul_nonneg (by positivity) H1.1
  have HD:conformalDot S.μ T.Y T.Y p≤C^2*(Real.sin p.2)^6:=by
    rw [conformal_twistEnergy_identity]
    have HH:=mul_le_mul H4 H1.2 H1.1 (by positivity : 0≤V^2*(Real.sin p.2)^4)
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left HH (by norm_num : (0:ℝ)≤4)).trans_eq ?_
    dsimp[C]
    rw [mul_pow,mul_pow,Real.sq_sqrt hK]
    ring
  refine ⟨h0,HD,?_⟩
  have rhs:0≤C*(Real.sin p.2)^3:=by positivity
  have HH:=Real.sqrt_le_sqrt HD
  rw [show C^2*(Real.sin p.2)^6=(C*(Real.sin p.2)^3)^2 by ring,Real.sqrt_sq_eq_abs,abs_of_nonneg rhs] at HH
  exact HH

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

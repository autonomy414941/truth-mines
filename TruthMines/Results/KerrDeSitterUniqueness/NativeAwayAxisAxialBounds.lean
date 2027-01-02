/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInteriorAxialLower
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonAxialLower
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInteriorAxialUpper
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonAxialUpper
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorocycleMaximum
import Mathlib.Tactic

/-! # Uniform axial radius away from the axes, including both horizons

Every point is either in the actual physical interior of fixed
margin or lies at bounded inward distance from its nearer horizon.
The common horizon disks and the actual interior estimates cover
these alternatives uniformly, without an upper modulus hypothesis. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def nativeNearestHorizonRight (x:ℝ):Bool:=decide (Real.pi/2<x)

theorem nativeNearestHorizonInward_le (S:Space)(x:ℝ):
    nativeOpenHorizonInwardDistance S (nativeNearestHorizonRight x) x≤S.μ*x ∧
    nativeOpenHorizonInwardDistance S (nativeNearestHorizonRight x) x≤S.μ*(Real.pi-x):=by
  by_cases h:Real.pi/2<x
  · simp [nativeNearestHorizonRight,h,nativeOpenHorizonInwardDistance]
    exact mul_le_mul_of_nonneg_left (by linarith) S.μ_pos.le
  · simp [nativeNearestHorizonRight,h,nativeOpenHorizonInwardDistance]
    exact mul_le_mul_of_nonneg_left (by linarith) S.μ_pos.le

/-- Both uniform estimates hold for any actual sequence in the fixed
spin, bounded horizon-area family with the fixed angular margin. -/
theorem nativeAwayAxis_axial_sequence_bounds {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(p:ℕ→OrbitPlane)
    (hΛS:∀n,(S n).Λ=Λ)(hJT:∀n,(T n).J=J)
    (hLeft:∀n,(S n).horizonAreaLeft≤A)(hRight:∀n,(S n).horizonAreaRight≤A)
    (hp:∀n,p n∈Icc 0 Real.pi ×ˢ Icc δ (Real.pi-δ)):
    ∃ C≥0,∀ᶠ n in atTop,-C≤Real.log ((S n).V (p n)) ∧ (S n).V (p n)≤C:=by
  let right:=fun n=>nativeNearestHorizonRight (p n).1
  let c:=fun n=>(p n).2
  have hc(n:ℕ):c n∈Icc δ (Real.pi-δ):=(hp n).2
  obtain ⟨r,hR,L,hL,HL⟩:=nativeOpenHorizon_logAxial_lower_local
    hΛ hJ hδ hδ' S T right c hΛS hJT hLeft hRight hc
  obtain ⟨s,hS,U,hU,HU⟩:=nativeOpenHorizon_axial_upper_local
    hΛ hJ hδ hδ' S T right c hΛS hJT hLeft hRight hc
  let b:=min δ (min (r/2) (s/2))
  have hb:0<b:=lt_min hδ (lt_min (by positivity) (by positivity))
  have hbδ:b≤δ:=min_le_left _ _
  have hbr:b≤r/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hbs:b≤s/2:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨L',hL',HL'⟩:=nativeInterior_logAxial_lower hΛ hJ hb (hbδ.trans_lt hδ')
  obtain ⟨U',hU',HU'⟩:=nativeInterior_axial_upper hΛ hJ hb (hbδ.trans_lt hδ')
  let C:=max (max L U) (max L' U')
  have hC:0≤C:=(hL.trans (le_max_left _ _)).trans (le_max_left _ _)
  have hCL:L≤C:=(le_max_left _ _).trans (le_max_left _ _)
  have hCU:U≤C:=(le_max_right _ _).trans (le_max_left _ _)
  have hCL':L'≤C:=(le_max_left _ _).trans (le_max_right _ _)
  have hCU':U'≤C:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [HL,HU] with n hnL hnU
  let d:=nativeOpenHorizonInwardDistance (S n) (right n) (p n).1
  have hd:0≤d:=nativeOpenHorizonInwardDistance_nonneg (S n) (right n) (hp n).1
  by_cases h:b≤d
  · let z:=physicalPointOfOrbit (S n) (p n)
    have hdist:=nativeNearestHorizonInward_le (S n) (p n).1
    have hx:z 0∈Icc b ((S n).μ*Real.pi-b):=by
      change (S n).μ*(p n).1∈_
      exact ⟨h.trans hdist.1,by dsimp [d,right] at h; nlinarith only [h,hdist.2]⟩
    have hy:z 1∈Icc b (Real.pi-b):=by
      change (p n).2∈_
      exact ⟨hbδ.trans (hp n).2.1,by linarith [(hp n).2.2]⟩
    have H0:=HL' (S n) (T n) z (hΛS n) (hJT n) hx hy
    have H1:=HU' (S n) (T n) z (hΛS n) (hJT n) hx hy
    have he:physicalCoord (S n) (T n) 1 z=Real.log ((S n).V (p n)):=by
      change (BulkVariation.actualTargetBackground (S n) (T n)).p (physicalTargetPoint (S n) z)=_
      rw [nativeOpenHorizon_target_p_eq,show physicalTargetPoint (S n) z=p n from physicalTargetPoint_ofOrbit _ _]
    have he':physicalTargetScalar (S n) (S n).V z=(S n).V (p n):=
      congrArg (S n).V (physicalTargetPoint_ofOrbit _ _)
    rw [he] at H0
    rw [he'] at H1
    exact ⟨(neg_le_neg hCL').trans H0,H1.trans hCU'⟩
  · have hdb:d<b:=lt_of_not_ge h
    let w:=nativeOpenHorizonRadialPoint3 d (c n)
    have hw:w∈closedBall (nativeOpenHorizonCenter3 (c n)) r:=by
      rw [mem_closedBall,show dist w (nativeOpenHorizonCenter3 (c n))=d from nativeOpenHorizonRadialPoint3_dist hd _]
      linarith
    have H0:=hnL w hw
    have he:horizonLogAxial3 (S n) (right n) w=Real.log ((S n).V (p n)):=by
      have E:=nativeOpenHorizonLogAxial3_at (S n) (right n) (hp n).1 (c n)
      exact E
    let z:=microscopicEuclidean (d,0)
    have hz:z∈ball (0:E₂) s:=by
      have H:=microscopicEuclidean_norm_le (d,0)
      simp only [abs_zero,add_zero,abs_of_nonneg hd] at H
      rw [mem_ball,dist_zero_right]
      exact H.trans_lt (by linarith)
    have H1:=hnU z hz
    have he':nativeOpenHorizonPull (S n) (right n) (c n) (S n).V z=(S n).V (p n):=by
      change (S n).V (horizonOrbit (S n) (right n) (d,c n+0))=_
      rw [add_zero]
      exact congrArg (S n).V (nativeOpenHorizonInwardDistance_eq (S n) (right n) (p n).1 (c n))
    rw [he] at H0
    rw [he'] at H1
    exact ⟨(neg_le_neg hCL).trans H0,(le_abs_self _).trans (H1.trans hCU)⟩

/-- Uniform fixed-spin bands, both horizons included, with no upper
bound imposed on the original conformal modulus. -/
theorem fixedSpin_awayAxis_axial_bounds {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p∈Icc 0 Real.pi ×ˢ Icc δ (Real.pi-δ),
      -C≤Real.log (S.V p) ∧ S.V p≤C:=by
  by_contra! hn
  have H(n:ℕ):∃(S:Space)(T:GlobalTwist S)(p:OrbitPlane),
      S.Λ=Λ ∧ T.J=J ∧ S.horizonAreaLeft≤A ∧ S.horizonAreaRight≤A ∧
      p∈Icc 0 Real.pi ×ˢ Icc δ (Real.pi-δ) ∧
      (Real.log (S.V p)< -(n:ℝ)∨(n:ℝ)<S.V p):=by
    obtain ⟨S,T,hS,hT,hL,hR,p,hp,hbad⟩:=hn (n:ℝ) (Nat.cast_nonneg n)
    refine ⟨S,T,p,hS,hT,hL,hR,hp,?_⟩
    by_cases h:-(n:ℝ)≤Real.log (S.V p)
    · exact Or.inr (hbad h)
    · exact Or.inl (lt_of_not_ge h)
  choose S T p hS hT hL hR hp hbad using H
  obtain ⟨C,hC,HC⟩:=nativeAwayAxis_axial_sequence_bounds
    hΛ hJ hδ hδ' S T p hS hT hL hR hp
  obtain ⟨N,hN⟩:=exists_nat_gt C
  obtain ⟨n,hn,hgood⟩:=(eventually_ge_atTop N |>.and HC).exists
  have hgt:C<(n:ℝ):=hN.trans_le (Nat.cast_le.mpr hn)
  rcases hbad n with h|h <;> linarith [hgood.1,hgood.2]

theorem fixedSpin_awayAxis_X_floor {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ m>0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p∈Icc 0 Real.pi ×ˢ Icc δ (Real.pi-δ),m≤(S.V p)^2:=by
  obtain ⟨C,hC,H⟩:=fixedSpin_awayAxis_axial_bounds (A:=A) hΛ hJ hδ hδ'
  refine ⟨Real.exp (-2*C),Real.exp_pos _,?_⟩
  intro S T hS hT hL hR p hp
  have hY:p.2∈Ioo 0 Real.pi:=⟨hδ.trans_le hp.2.1,by linarith [hp.2.2]⟩
  have hv:0<S.V p:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hY.1 hY.2) (vProfile_pos S _)
  have h:=H S T hS hT hL hR p hp
  have E:=Real.exp_le_exp.mpr (show -2*C≤Real.log (S.V p)+Real.log (S.V p) by linarith [h.1])
  rw [Real.exp_add,Real.exp_log hv] at E
  simpa [pow_two] using E

/-- The actual positive X-floor on the two outer collar lines
discharges the sole remaining hypothesis of the normalized-twist
maximum theorem, uniformly up to all four corners. -/
theorem fixedSpin_axisNormalizedTwist_collar_bound {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ B≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀ north:Bool,∀z∈BulkVariation.relativeAxisCollar north δ,
      |BulkVariation.nativeAxisNormalizedTwist S T north z|≤B:=by
  obtain ⟨m,hm,H⟩:=fixedSpin_awayAxis_X_floor (A:=A) hΛ hJ hδ hδ'
  refine ⟨8*|J|/m,by positivity,?_⟩
  intro S T hS hT hL hR north z hz
  have hOuter:∀x∈Icc 0 Real.pi,m≤(S.V (x,BulkVariation.relativeAxisCollarOuter north δ))^2:=by
    intro x hx
    apply H S T hS hT hL hR
    refine ⟨hx,?_⟩
    cases north
    · change Real.pi-δ∈Icc δ (Real.pi-δ)
      exact ⟨by linarith,le_rfl⟩
    · change δ∈Icc δ (Real.pi-δ)
      exact ⟨le_rfl,by linarith⟩
  have E:=BulkVariation.nativeAxisNormalizedTwist_collar_bound_of_outer_floor
    S T north hδ (hδ'.trans (by linarith [Real.pi_pos])) hm hOuter z hz
  rwa [hT] at E

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end

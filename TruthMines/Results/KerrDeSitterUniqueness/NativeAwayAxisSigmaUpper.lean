/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonQMoments
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSignedSourceSup
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisSigmaLower
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInteriorSigmaUpperBound
import Mathlib.Tactic

/-! Uniform upper bounds for the actual conformal factor on the
closed angular band. The reflected open-horizon source moment and
the genuine signed Green estimate yield the remaining upper bound
without imposing an upper bound on the conformal modulus. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem nativeOpenHorizon_Q_upper_local {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(right:ℕ→Bool)(c:ℕ→ℝ)
    (hΛS:∀n,(S n).Λ=Λ)(hJT:∀n,(T n).J=J)
    (hLeft:∀n,(S n).horizonAreaLeft≤A)(hRight:∀n,(S n).horizonAreaRight≤A)
    (hc:∀n,c n∈Icc δ (Real.pi-δ)):
    ∃ r>0,∃ C≥0,∀ᶠ n in atTop,∀z∈closedBall (0:E₂) r,
      |nativeOpenHorizonQ (S n) (T n) (right n) (c n) z|≤C:=by
  obtain ⟨r,hr,p,hp,M,hM,N,hN,H⟩:=nativeOpenHorizon_Q_source_moments
    hΛ hJ hδ hδ' S T right c hΛS hJT hLeft hRight hc
  obtain ⟨C,hC,HC⟩:=disk_signed_source_local_sup hr hp hM hN
  refine ⟨r,hr,C,hC,?_⟩
  filter_upwards [H] with n hn
  let q:=nativeOpenHorizonQ (S n) (T n) (right n) (c n)
  obtain ⟨hs,_,hi,hm,hiD,hmD⟩:=hn
  have hsub:ball (0:E₂) (2*r)⊆ball 0 (3*r):=ball_subset_ball (by linarith)
  have hm':(∫z in ball (0:E₂) (2*r),|q z|)≤M:=
    (setIntegral_mono_set hi (Eventually.of_forall fun z=>abs_nonneg (q z))
      hsub.eventuallySubset).trans hm
  have hmD':(∫z in ball (0:E₂) (2*r),|Δ q z|^p)≤N:=
    (setIntegral_mono_set hiD (Eventually.of_forall fun z=>Real.rpow_nonneg (abs_nonneg (Δ q z)) _)
      hsub.eventuallySubset).trans hmD
  exact HC 0 q (hs.mono (ball_subset_ball (by linarith))) (hi.mono_set hsub) hm'
    (hiD.mono_set hsub) hmD'

/-- The signed Green upper bound covers every sequence of points
away from the polar axes, using the nearest actual horizon. -/
theorem nativeAwayAxis_sigma_sequence_upper {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(p:ℕ→OrbitPlane)
    (hΛS:∀n,(S n).Λ=Λ)(hJT:∀n,(T n).J=J)
    (hLeft:∀n,(S n).horizonAreaLeft≤A)(hRight:∀n,(S n).horizonAreaRight≤A)
    (hp:∀n,p n∈Icc 0 Real.pi ×ˢ Icc δ (Real.pi-δ)):
    ∃ C≥0,∀ᶠ n in atTop,(S n).a (p n)≤C:=by
  let right:=fun n=>nativeNearestHorizonRight (p n).1
  let c:=fun n=>(p n).2
  have hc(n:ℕ):c n∈Icc δ (Real.pi-δ):=(hp n).2
  obtain ⟨R,hR,K,hK,HK⟩:=nativeOpenHorizon_Q_upper_local
    hΛ hJ hδ hδ' S T right c hΛS hJT hLeft hRight hc
  obtain ⟨L,hL,HL⟩:=fixedSpin_awayAxis_axial_bounds (A:=A) hΛ hJ hδ hδ'
  let b:=min δ (R/2)
  have hb:0<b:=lt_min hδ (by positivity)
  have hbδ:b≤δ:=min_le_left _ _
  have hbR:b≤R/2:=min_le_right _ _
  obtain ⟨U,HU⟩:=fixedSpin_interior_sigma_upper_physical hΛ hJ hb (hbδ.trans_lt hδ')
  let C:=max (K+L) U
  refine ⟨C,(add_nonneg hK hL).trans (le_max_left _ _),?_⟩
  filter_upwards [HK] with n hn
  let d:=nativeOpenHorizonInwardDistance (S n) (right n) (p n).1
  have hd:0≤d:=nativeOpenHorizonInwardDistance_nonneg (S n) (right n) (hp n).1
  by_cases h:b≤d
  · let w:=physicalPointOfOrbit (S n) (p n)
    have hdist:=nativeNearestHorizonInward_le (S n) (p n).1
    have hx:w 0∈Icc b ((S n).μ*Real.pi-b):=by
      change (S n).μ*(p n).1∈_
      exact ⟨h.trans hdist.1,by dsimp [d,right] at h; nlinarith only [h,hdist.2]⟩
    have hy:w 1∈Icc b (Real.pi-b):=by
      change (p n).2∈_
      exact ⟨hbδ.trans (hp n).2.1,by linarith [(hp n).2.2]⟩
    have hspin:actualSpin (S n)=(T n).J:=(T n).komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
    have H:=HU (S n) (hΛS n) (hspin.trans (hJT n)) w hx hy
    have he:physicalTargetScalar (S n) (S n).a w=(S n).a (p n):=
      congrArg (S n).a (physicalTargetPoint_ofOrbit _ _)
    rw [he] at H
    exact H.trans (le_max_right _ _)
  · have hdb:d<b:=lt_of_not_ge h
    let z:=microscopicEuclidean (d,0)
    have hz:z∈closedBall (0:E₂) R:=by
      have H:=microscopicEuclidean_norm_le (d,0)
      simp only [abs_zero,add_zero,abs_of_nonneg hd] at H
      exact mem_closedBall_zero_iff.mpr (H.trans (by linarith))
    have H0: nativeOpenHorizonQ (S n) (T n) (right n) (c n) z≤K:=
      (le_abs_self _).trans (hn z hz)
    have he:nativeOpenHorizonQ (S n) (T n) (right n) (c n) z=(actualTargetBackground (S n) (T n)).q (p n):=by
      change (actualTargetBackground (S n) (T n)).q (horizonOrbit (S n) (right n) (d,c n+0))=_
      rw [add_zero]
      exact congrArg (actualTargetBackground (S n) (T n)).q
        (nativeOpenHorizonInwardDistance_eq (S n) (right n) (p n).1 (c n))
    rw [he] at H0
    have he':(actualTargetBackground (S n) (T n)).q (p n)=
        (S n).a (p n)+Real.log ((S n).V (p n)):=
      congrFun (nativeRegularFields_conformalLogField (S n) (T n)) (p n)
    rw [he'] at H0
    have H1: -L≤Real.log ((S n).V (p n)):=
      (HL (S n) (T n) (hΛS n) (hJT n) (hLeft n) (hRight n) (p n) (hp n)).1
    exact (show (S n).a (p n)≤K+L by linarith).trans (le_max_left _ _)

/-- Actual conformal-factor upper bound on the closed angular band,
for fixed nonzero spin and bounded horizon areas. -/
theorem fixedSpin_awayAxis_sigma_upper {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p∈Icc 0 Real.pi ×ˢ Icc δ (Real.pi-δ),S.a p≤C:=by
  by_contra! hn
  have H(n:ℕ):∃(S:Space)(T:GlobalTwist S)(p:OrbitPlane),
      S.Λ=Λ ∧ T.J=J ∧ S.horizonAreaLeft≤A ∧ S.horizonAreaRight≤A ∧
      p∈Icc 0 Real.pi ×ˢ Icc δ (Real.pi-δ) ∧ (n:ℝ)<S.a p:=by
    obtain ⟨S,T,hS,hT,hL,hR,p,hp,hbad⟩:=hn (n:ℝ) (Nat.cast_nonneg n)
    exact ⟨S,T,p,hS,hT,hL,hR,hp,hbad⟩
  choose S T p hS hT hL hR hp hbad using H
  obtain ⟨C,hC,HC⟩:=nativeAwayAxis_sigma_sequence_upper
    hΛ hJ hδ hδ' S T p hS hT hL hR hp
  obtain ⟨N,hN⟩:=exists_nat_gt C
  obtain ⟨n,hn,hgood⟩:=(eventually_ge_atTop N |>.and HC).exists
  have hgt:C<(n:ℝ):=hN.trans_le (Nat.cast_le.mpr hn)
  linarith [hbad n]

theorem fixedSpin_awayAxis_sigma_bounds {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p∈Icc 0 Real.pi ×ˢ Icc δ (Real.pi-δ),|S.a p|≤C:=by
  obtain ⟨L,hL,HL⟩:=fixedSpin_awayAxis_sigma_lower (A:=A) hΛ hJ hδ hδ'
  obtain ⟨U,hU,HU⟩:=fixedSpin_awayAxis_sigma_upper (A:=A) hΛ hJ hδ hδ'
  refine ⟨max L U,hL.trans (le_max_left _ _),?_⟩
  intro S T hS hT hLe hRi p hp
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (HL S T hS hT hLe hRi p hp),
    (HU S T hS hT hLe hRi p hp).trans (le_max_right _ _)⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end

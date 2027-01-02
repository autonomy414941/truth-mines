/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentNariaiMatch
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCanonicalEquatorialChart
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNonmodelAreaCompactness
import Mathlib.Tactic

/-! # Signed native model image

The exact physical mass and root branches exhaust the frozen model
predicate. Reversal of the horizon labels also reverses the signed
angular momentum: the negative separation branch uses the actual
Kerr parameters of charge minus J. The compact interval cutoff uses
the actual smaller area, and both oriented areas are retained.
Conditional on a continuously realized normalized chart curve with
these parameters, its compact image is exactly the model locus
relative to the fixed area/charge window.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 350000
open Set Real
open scoped NNReal Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.TimeScale

namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches.SeparationInverse

variable {Λ J:ℝ}{K:FixedSpinAreaLevels Λ J}{B:K.MassBranches}
variable (I:B.SeparationInverse)

/-- Literal physical parameters on the signed curve, before reversing
the signed Komar charge on its negative branch. -/
def SignedKerrMatch (d:ℝ)(P:SubextremalKerrDeSitterParams):Prop :=
  P.Λ=Λ ∧ P.komarAngularMomentum=J ∧ P.M=I.signedKerrMass d ∧
  P.a=I.signedAngular d ∧ P.r_m=I.signedInner d ∧
  P.r_b=I.signedMidpoint d-|d| ∧ P.r_c=I.signedMidpoint d+|d|

/-- Genuine raw model witnesses, with their actual signed branch. -/
def SignedModelAt (d:ℝ)(S:Space):Prop :=
  (d=0 ∧ ∃Q:KerrNariaiParams,Q.Λ=Λ ∧ Q.komarAngularMomentum=|J| ∧
    Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q)) ∨
  (d≠0 ∧ ∃P:SubextremalKerrDeSitterParams,I.SignedKerrMatch d P ∧
    Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S
      (if 0<d then P else CanonicalFlux.reverseSpin P)))

theorem signedModelAt_isModel {d:ℝ}{S:Space}(h:I.SignedModelAt d S):IsModel S:=by
  rcases h with ⟨_,Q,_,_,hQ⟩|⟨_,P,_,hP⟩
  · exact Or.inr ⟨Q,hQ⟩
  · exact Or.inl ⟨_,hP⟩

private theorem signedKerrMatch_neg {d:ℝ}{P:SubextremalKerrDeSitterParams}
    (h:I.SignedKerrMatch d P):I.SignedKerrMatch (-d) P:=by
  obtain ⟨a,b,c,e,f,g,k⟩:=h
  obtain ⟨_,hm,hi,ha,hM⟩:=I.signed_curves_even d
  exact ⟨a,b,c.trans hM.symm,e.trans ha.symm,f.trans hi.symm,
    by rw [hm,abs_neg];exact g,by rw [hm,abs_neg];exact k⟩

private theorem reverseSpin_reverse (P:SubextremalKerrDeSitterParams):
    CanonicalFlux.reverseSpin (CanonicalFlux.reverseSpin P)=P:=by
  cases P
  simp [CanonicalFlux.reverseSpin]

private theorem signedKerrMatch_unique {d:ℝ}{P Q:SubextremalKerrDeSitterParams}
    (hp:I.SignedKerrMatch d P)(hq:I.SignedKerrMatch d Q):P=Q:=by
  obtain ⟨hL,_,hM,ha,hi,hb,hc⟩:=hp
  obtain ⟨gL,_,gM,ga,gi,gb,gc⟩:=hq
  have eL:=hL.trans gL.symm
  have eM:=hM.trans gM.symm
  have ea:=ha.trans ga.symm
  have ei:=hi.trans gi.symm
  have eb:=hb.trans gb.symm
  have ec:=hc.trans gc.symm
  cases P
  cases Q
  simp_all

private theorem ordered_match (P:SubextremalKerrDeSitterParams)
    (hl:P.Λ=Λ)(hj:P.komarAngularMomentum=J):
    ∃d∈B.interiorSeparationInterval,I.SignedKerrMatch d P:=by
  let v:ℝ:=(physicalModelMass P)^2
  have H:=B.actual_model_exhausted P hl hj
  change v∈K.interiorMassInterval ∧ P.M=fixedSpinMass Λ J (sqrt v) ∧
    P.a=fixedSpinAngular J (sqrt v) ∧ P.r_m=B.innerRadius v ∧
    P.r_b=B.blackRadius v ∧ P.r_c=B.cosmRadius v ∧ _ at H
  obtain ⟨hv,hM,ha,hm,hb,hc,_⟩:=H
  let d:=B.separation v
  have hd:d∈B.interiorSeparationInterval:=B.separation_mem_open hv
  have hds:d∈B.signedDomain:=⟨(neg_lt_zero.mpr B.coldSeparation_pos).trans hd.1,hd.2⟩
  have he:I.signedLevel d=v:=by
    unfold signedLevel
    rw [abs_of_pos hd.1]
    exact I.left_inv (Ioo_subset_Icc_self hv)
  have hpair:=I.radius_pair hds
  rw [he] at hpair
  exact ⟨d,hd,hl,hj,by simpa [signedKerrMass,signedPhysicalMass,he] using hM,
    by simpa [signedAngular,signedPhysicalMass,he] using ha,
    by simpa [signedInner,he] using hm,hb.trans hpair.1.symm,hc.trans hpair.2.symm⟩

private theorem nariai_area (Q:KerrNariaiParams)(hl:Q.Λ=Λ)
    (hj:Q.komarAngularMomentum=|J|):Q.horizonArea=4*Real.pi*K.n:=by
  rw [K.nariai_upper_area Q hl hj]
  unfold KerrNariaiParams.horizonArea
  rw [hl]
  ring

include K in
private theorem nariai_unique (P Q:KerrNariaiParams)
    (hp:P.Λ=Λ)(hs:P.komarAngularMomentum=|J|)
    (hq:Q.Λ=Λ)(ht:Q.komarAngularMomentum=|J|):P=Q:=
  KerrNariaiParams.parameters_eq_of_area P Q (hp.trans hq.symm)
    ((nariai_area (K:=K) P hp hs).trans (nariai_area (K:=K) Q hq ht).symm)

private theorem kerr_invariants_native (S:Space)(T:GlobalTwist S)
    (P:SubextremalKerrDeSitterParams)(h:Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S P)):
    P.Λ=S.Λ ∧ S.horizonAreaLeft≠S.horizonAreaRight ∧
    smallerArea S=P.blackHoleArea ∧ largerArea S=P.cosmologicalArea ∧
    (if S.horizonAreaLeft<S.horizonAreaRight then P.komarAngularMomentum
      else -P.komarAngularMomentum)=T.J:=by
  obtain ⟨D⟩:=ricci_to_reducedConformalRouthianPackage S
  have he:D.J=T.J:=(actualSpin_eq S D).symm.trans
    (T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩)
  simpa only [smallerArea,largerArea,he] using Transition.kerr_invariants S D P h

private theorem nariai_invariants_native (S:Space)(T:GlobalTwist S)
    (Q:KerrNariaiParams)(h:Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q)):
    Q.Λ=S.Λ ∧ S.horizonAreaLeft=Q.horizonArea ∧ S.horizonAreaRight=Q.horizonArea ∧
    Q.komarAngularMomentum=|T.J|:=by
  obtain ⟨D⟩:=ricci_to_reducedConformalRouthianPackage S
  have he:D.J=T.J:=(actualSpin_eq S D).symm.trans
    (T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩)
  simpa only [he] using Transition.nariai_invariants S D Q h

/-- Every actual fixed-charge model occurs on the signed physical
branch, including the confluent Kerr--Nariai parameter. -/
theorem signedModelAt_of_model (S:Space)(T:GlobalTwist S)(hl:S.Λ=Λ)
    (hj:T.J=J)(h:IsModel S):∃d∈B.signedDomain,I.SignedModelAt d S:=by
  rcases h with ⟨P,hP⟩|⟨Q,hQ⟩
  · obtain ⟨hL,_,_,_,hJ⟩:=kerr_invariants_native S T P hP
    by_cases ho:S.horizonAreaLeft<S.horizonAreaRight
    · rw [ite_eq_left ho,hj] at hJ
      obtain ⟨d,hd,hm⟩:=I.ordered_match P (hL.trans hl) hJ
      exact ⟨d,⟨(neg_lt_zero.mpr B.coldSeparation_pos).trans hd.1,hd.2⟩,
        Or.inr ⟨hd.1.ne',P,hm,by simpa only [ite_eq_left hd.1] using hP⟩⟩
    · rw [ite_eq_right ho,hj] at hJ
      let P' := CanonicalFlux.reverseSpin P
      have hP'L:P'.Λ=Λ:=hL.trans hl
      have hP'J:P'.komarAngularMomentum=J:=by
        rw [CanonicalFlux.reverse_spin,hJ]
      obtain ⟨d,hd,hm⟩:=I.ordered_match P' hP'L hP'J
      have hd':-d∈B.signedDomain:=⟨neg_lt_neg hd.2,(neg_neg_of_pos hd.1).trans B.coldSeparation_pos⟩
      refine ⟨-d,hd',Or.inr ⟨neg_ne_zero.mpr hd.1.ne',P',I.signedKerrMatch_neg hm,?_⟩⟩
      simpa only [ite_eq_right (not_lt.mpr (neg_nonpos.mpr hd.1.le)),P',reverseSpin_reverse] using hP
  · obtain ⟨hL,_,_,hJ⟩:=nariai_invariants_native S T Q hQ
    exact ⟨0,B.signedDomain_zero,Or.inl ⟨rfl,Q,hL.trans hl,by simpa only [hj] using hJ,hQ⟩⟩

private theorem matched_areas {d:ℝ}{P:SubextremalKerrDeSitterParams}
    (h:I.SignedKerrMatch d P):
    P.blackHoleArea=4*Real.pi*I.leftAreaRadius |d| ∧
    P.cosmologicalArea=4*Real.pi*I.leftAreaRadius (-|d|):=by
  obtain ⟨hL,_,_,ha,_,hb,hc⟩:=h
  have hm:I.signedMidpoint |d|=I.signedMidpoint d:=by simp [signedMidpoint,signedLevel]
  have hA:I.signedAngular |d|=I.signedAngular d:=by simp [signedAngular,signedPhysicalMass,signedLevel]
  have hm':I.signedMidpoint (-|d|)=I.signedMidpoint d:=(I.signed_curves_even |d|).2.1.trans hm
  have hA':I.signedAngular (-|d|)=I.signedAngular d:=(I.signed_curves_even |d|).2.2.2.1.trans hA
  constructor
  · unfold SubextremalKerrDeSitterParams.blackHoleArea leftAreaRadius
    rw [hb,ha,hL,hm,hA]
    ring
  · unfold SubextremalKerrDeSitterParams.cosmologicalArea leftAreaRadius
    rw [hc,ha,hL,hm',hA']
    ring

private theorem reverse_areas (P:SubextremalKerrDeSitterParams):
    (CanonicalFlux.reverseSpin P).blackHoleArea=P.blackHoleArea ∧
    (CanonicalFlux.reverseSpin P).cosmologicalArea=P.cosmologicalArea:=by
  simp [CanonicalFlux.reverseSpin,SubextremalKerrDeSitterParams.blackHoleArea,
    SubextremalKerrDeSitterParams.cosmologicalArea,kdsXiScalar]

/-- Exact actual oriented left/right areas and smaller area. The signed
parameter is oriented by the actual fixed nonzero Komar charge. -/
theorem signedModelAt_areas {d:ℝ}(S:Space)(T:GlobalTwist S)(hj:T.J=J)
    (h:I.SignedModelAt d S):
    S.horizonAreaLeft=4*Real.pi*I.leftAreaRadius d ∧
    S.horizonAreaRight=4*Real.pi*I.leftAreaRadius (-d) ∧
    smallerArea S=4*Real.pi*I.leftAreaRadius |d|:=by
  rcases h with ⟨rfl,Q,hL,hJ,hQ⟩|⟨hne,P,hm,hP⟩
  · obtain ⟨_,hA,hB,_⟩:=nariai_invariants_native S T Q hQ
    have h:=nariai_area (K:=K) Q hL hJ
    simp [I.leftAreaRadius_zero,smallerArea,hA,hB,h]
  · have hJ:=hm.2.1
    have ⟨hAb,hAc⟩:=I.matched_areas hm
    rcases lt_or_gt_of_ne hne with hd|hd
    · rw [ite_eq_right (not_lt.mpr hd.le)] at hP
      obtain ⟨_,hn,hA,hB,hs⟩:=kerr_invariants_native S T _ hP
      rw [CanonicalFlux.reverse_spin,hJ,hj] at hs
      have ho:¬S.horizonAreaLeft<S.horizonAreaRight:=by
        intro hlt
        rw [ite_eq_left hlt] at hs
        exact K.spinNe (by linarith)
      have hlt:S.horizonAreaRight<S.horizonAreaLeft:=
        lt_of_le_of_ne (le_of_not_gt ho) hn.symm
      rw [(reverse_areas P).1,hAb] at hA
      rw [(reverse_areas P).2,hAc] at hB
      have he:S.horizonAreaLeft=4*Real.pi*I.leftAreaRadius d:=by
        simpa [largerArea,max_eq_left hlt.le,abs_of_neg hd] using hB
      have he':S.horizonAreaRight=4*Real.pi*I.leftAreaRadius (-d):=by
        simpa [smallerArea,min_eq_right hlt.le,abs_of_neg hd] using hA
      exact ⟨he,he',hA⟩
    · rw [ite_eq_left hd] at hP
      obtain ⟨_,hn,hA,hB,hs⟩:=kerr_invariants_native S T _ hP
      rw [hJ,hj] at hs
      have hlt:S.horizonAreaLeft<S.horizonAreaRight:=by
        by_contra ho
        rw [ite_eq_right ho] at hs
        exact K.spinNe (by linarith)
      rw [hAb] at hA
      rw [hAc] at hB
      exact ⟨by simpa [smallerArea,min_eq_left hlt.le,abs_of_pos hd] using hA,
        by simpa [largerArea,max_eq_right hlt.le,abs_of_pos hd] using hB,hA⟩

/-- The actual compact window omits the cold endpoints with a strict
margin; the margin follows from the actual smaller-area cutoff. -/
theorem signed_model_window_cutoff {a:ℝ}(ha:4*Real.pi*K.c<a):
    ∃d0∈B.interiorSeparationInterval,∀ S:Space,∀ T:GlobalTwist S,
      S.Λ=Λ→T.J=J→a≤smallerArea S→IsModel S→
      ∃d∈Ioo (-d0) d0,I.SignedModelAt d S:=by
  have hp:0<4*Real.pi:=by positivity
  have ha':K.c<a/(4*Real.pi):=(lt_div_iff₀ hp).mpr (by linarith)
  obtain ⟨d0,hd0,hcut⟩:=I.positive_window_cutoff ha'
  refine ⟨d0,hd0,?_⟩
  intro S T hl hj hA hm
  obtain ⟨d,hd,h⟩:=I.signedModelAt_of_model S T hl hj hm
  have he:smallerArea S=4*Real.pi*I.leftAreaRadius |d|:=(I.signedModelAt_areas S T hj h).2.2
  have hd0s:d0∈B.signedDomain:=⟨(neg_lt_zero.mpr B.coldSeparation_pos).trans hd0.1,hd0.2⟩
  have hds:|d|∈B.signedDomain:=⟨(neg_lt_zero.mpr B.coldSeparation_pos).trans_le (abs_nonneg _),abs_lt.mpr hd⟩
  have habs:|d|<d0:=by
    by_contra hn
    have hle:=I.leftAreaRadius_strictAnti.antitoneOn hd0s hds (le_of_not_gt hn)
    have H:4*Real.pi*I.leftAreaRadius |d|<a:=by
      simpa only [mul_comm (4*Real.pi)] using (lt_div_iff₀ hp).mp (hle.trans_lt hcut)
    exact (not_lt_of_ge (he ▸ hA)) H
  exact ⟨d,abs_lt.mp habs,h⟩

/-- Equal signed parameters and charge give the exact same normalized
chart whenever the representative has the actual equatorial parity. -/
theorem signedModelAt_chart_eq {d:ℝ}(S R:Space)(T:GlobalTwist S)(Q:GlobalTwist R)
    (hT:T.J=J)(hQ:Q.J=J)(hS:I.SignedModelAt d S)(hR:I.SignedModelAt d R)
    (heq:EquatorialRegular R Q):
    meanZeroHolderChart S T=meanZeroHolderChart R Q:=by
  have hJ:T.J=Q.J:=hT.trans hQ.symm
  have hn:T.J≠0:=hT ▸ K.spinNe
  rcases hS with ⟨h0,P,hPL,hPJ,⟨hSP⟩⟩|⟨hne,P,hPm,⟨hSP⟩⟩
  · rcases hR with ⟨_,P',hP'L,hP'J,⟨hRP⟩⟩|⟨hne,_,_,_⟩
    · have he:=nariai_unique (K:=K) P P' hPL hPJ hP'L hP'J
      subst P'
      obtain ⟨E⟩:=Transition.extension_exists (Transition.between hSP hRP)
      exact equatorial_chart_transport E T Q hJ hn heq
    · exact (hne h0).elim
  · rcases hR with ⟨h0,_,_,_,_⟩|⟨_,P',hP'm,⟨hRP⟩⟩
    · exact (hne h0).elim
    · have he:=I.signedKerrMatch_unique hPm hP'm
      subst P'
      obtain ⟨E⟩:=Transition.extension_exists (Transition.between hSP hRP)
      exact equatorial_chart_transport E T Q hJ hn heq

/-- A continuous curve of genuinely realized signed models supplies
both the closed-model-image input and the relative local-curve input
for the existing area continuation proof. No curve is constructed or
assumed to exhaust models; exhaustion was proved above. -/
theorem signed_realized_curve_window {a b:ℝ}(ha:4*Real.pi*K.c<a)
    (Φ:ℝ→MeanZeroHolderSpace)(hΦ:ContinuousOn Φ B.signedDomain)
    (hreal:∀d∈B.signedDomain,∃ R:Space,∃Q:GlobalTwist R,
      R.Λ=Λ ∧ Q.J=J ∧ I.SignedModelAt d R ∧ EquatorialRegular R Q ∧
      meanZeroHolderChart R Q=Φ d):
    ∃d0∈B.interiorSeparationInterval,
      IsCompact (Φ '' Icc (-d0) d0) ∧
      StrictAntiOn (fun d=>chartArea 0 (Φ d).1) (Icc (-d0) d0) ∧
      (∀ S:Space,∀ T:GlobalTwist S,fixedSpinWindow Λ J a b S→
        (IsModel S↔meanZeroHolderChart S T∈Φ '' Icc (-d0) d0)) ∧
      (∀ S:Space,∀ T:GlobalTwist S,fixedSpinWindow Λ J a b S→IsModel S→
        ∃d∈Ioo (-d0) d0,Φ d=meanZeroHolderChart S T) ∧
      (∀d∈Icc (-d0) d0,∃ R:Space,∃Q:GlobalTwist R,
        R.Λ=Λ ∧ Q.J=J ∧ IsModel R ∧ meanZeroHolderChart R Q=Φ d):=by
  obtain ⟨d0,hd0,hcut⟩:=I.signed_model_window_cutoff ha
  have hsub:Icc (-d0) d0⊆B.signedDomain:=
    fun _ hd=>⟨(neg_lt_neg hd0.2).trans_le hd.1,hd.2.trans_lt hd0.2⟩
  have hA(d:ℝ)(hd:d∈Icc (-d0) d0):chartArea 0 (Φ d).1=4*Real.pi*I.leftAreaRadius d:=by
    obtain ⟨R,Q,_,hQ,hm,_,he⟩:=hreal d (hsub hd)
    rw [←he,(meanZeroHolderChart_areas R Q).1]
    exact (I.signedModelAt_areas R Q hQ hm).1
  have hanti:StrictAntiOn (fun d=>chartArea 0 (Φ d).1) (Icc (-d0) d0):=by
    intro x hx y hy hxy
    change chartArea 0 (Φ y).1<chartArea 0 (Φ x).1
    rw [hA _ hx,hA _ hy]
    exact mul_lt_mul_of_pos_left (I.leftAreaRadius_strictAnti (hsub hx) (hsub hy) hxy) (by positivity)
  have hfind(S:Space)(T:GlobalTwist S)(hw:fixedSpinWindow Λ J a b S)(hm:IsModel S):
      ∃d∈Ioo (-d0) d0,Φ d=meanZeroHolderChart S T:=by
    have hT:T.J=J:=(T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).symm.trans hw.2.1
    obtain ⟨d,hd,hM⟩:=hcut S T hw.1 hT hw.2.2.1 hm
    obtain ⟨R,Q,_,hQ,hR,heq,he⟩:=hreal d (hsub (Ioo_subset_Icc_self hd))
    exact ⟨d,hd,he.symm.trans (I.signedModelAt_chart_eq S R T Q hT hQ hM hR heq).symm⟩
  refine ⟨d0,hd0,isCompact_Icc.image_of_continuousOn (hΦ.mono hsub),hanti,?_,hfind,?_⟩
  · intro S T hw
    constructor
    · intro hm
      obtain ⟨d,hd,he⟩:=hfind S T hw hm
      exact ⟨d,Ioo_subset_Icc_self hd,he⟩
    · rintro ⟨d,hd,he⟩
      obtain ⟨R,Q,_,hQ,hM,_,hr⟩:=hreal d (hsub hd)
      have hT:T.J=J:=(T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).symm.trans hw.2.1
      exact meanZeroHolderChart_model_of_eq S R T Q (hT.trans hQ.symm)
        (he.symm.trans hr.symm) (I.signedModelAt_isModel hM)
  · intro d hd
    obtain ⟨R,Q,hL,hJ,hM,_,he⟩:=hreal d (hsub hd)
    exact ⟨R,Q,hL,hJ,I.signedModelAt_isModel hM,he⟩

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches.SeparationInverse
end

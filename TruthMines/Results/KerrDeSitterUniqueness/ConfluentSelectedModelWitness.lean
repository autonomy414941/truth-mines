/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentRawModelRealized
public import TruthMines.Results.KerrDeSitterUniqueness.NativeConfluentModelImage
import Mathlib.Tactic

/-! The selected actual realizations retain their signed physical model
witness and their true equatorial parity. This is the stronger
realization interface needed by the compact model-image criterion. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches.SeparationInverse.CurveClockFamily
variable {Λ J : ℝ} {K : FixedSpinAreaLevels Λ J} {B : K.MassBranches}
variable {S:B.SeparationInverse} (C:S.CurveClockFamily)

theorem actual_signed_model_realized_witness {d:ℝ} (hd:d∈B.signedDomain) :
    ∃ R:Space,∃ T:GlobalTwist R,
    R.Λ=Λ ∧ S.SignedModelAt d R ∧ EquatorialRegular R T ∧
    R.horizonAreaLeft=4*π*S.leftAreaRadius d ∧
    R.horizonAreaRight=4*π*S.leftAreaRadius (-d) ∧ C.RawModelAgrees d R T := by
  by_cases hzero:d=0
  · subst d
    obtain ⟨Q,hl,hJ,_,_,_,_⟩:=S.nariai_match_exists
    obtain ⟨D⟩:=Nariai.angleClock_exists Q
    let M:=Nariai.realized Q D (Nariai.model_einstein Q D)
    have hA:=nariai_signed_area (S:=S) Q hl hJ
    rcases lt_or_gt_of_ne K.spinNe with hn|hp
    · let M':=HorizonReversal.swap M
      obtain ⟨T0⟩:=globalTwist_exists M
      obtain ⟨T⟩:=globalTwist_exists M'
      have he:EquatorialRegular M' T:=swap_equatorialRegular M T0 T
        (Nariai.equatorialRegular Q D _ T0)
      have hi:S.SignedModelAt 0 M' := Or.inl ⟨rfl,Q,hl,hJ,
        ⟨HorizonReversal.swappedIsometry (Nariai.equivariantIsometry Q D _)⟩⟩
      refine ⟨M',T,hl,hi,he,?_,?_,?_⟩
      · change (HorizonReversal.swap M).horizonAreaLeft=_
        rw [HorizonReversal.swapped_areaLeft]
        exact (Nariai.area_right Q D _).trans hA
      · change (HorizonReversal.swap M).horizonAreaRight=_
        rw [HorizonReversal.swapped_areaRight,neg_zero]
        exact (Nariai.area_left Q D _).trans hA
      · exact C.raw_nariai_negative_agrees Q D hl hJ hn T
    · obtain ⟨T⟩:=globalTwist_exists M
      have he:EquatorialRegular M T:=Nariai.equatorialRegular Q D _ T
      have hi:S.SignedModelAt 0 M := Or.inl ⟨rfl,Q,hl,hJ,⟨Nariai.equivariantIsometry Q D _⟩⟩
      refine ⟨M,T,hl,hi,he,?_,?_,?_⟩
      · exact (Nariai.area_left Q D _).trans hA
      · rw [neg_zero]
        exact (Nariai.area_right Q D _).trans hA
      · exact C.raw_nariai_positive_agrees Q D hl hJ hp T
  · obtain ⟨P,hl,hJ,hM,ha,hm,hb,hc⟩:=S.signed_model_at hd hzero
    have hmatch:S.SignedKerrMatch d P:=⟨hl,hJ,hM,ha,hm,hb,hc⟩
    rcases lt_or_gt_of_ne hzero with hn|hp
    · let P':=CanonicalFlux.reverseSpin P
      have hJ':P'.komarAngularMomentum= -J := by
        change (CanonicalFlux.reverseSpin P).komarAngularMomentum=_
        rw [CanonicalFlux.reverse_spin,hJ]
      have ha':P'.a^2=(S.signedAngular d)^2 := by
        change (-P.a)^2=_
        rw [ha];ring
      obtain ⟨R⟩:=radialClock_exists P'
      obtain ⟨D⟩:=Kerr.angleClock_exists P'
      let M:=Kerr.realized P' R D (Kerr.model_einstein P' R D)
      let M':=HorizonReversal.swap M
      obtain ⟨T0⟩:=globalTwist_exists M
      obtain ⟨T⟩:=globalTwist_exists M'
      have he:EquatorialRegular M' T:=swap_equatorialRegular M T0 T
        (Kerr.equatorialRegular P' R D _ T0)
      have hi:S.SignedModelAt d M' := by
        refine Or.inr ⟨hzero,P,hmatch,?_⟩
        rw [ite_eq_right (not_lt.mpr hn.le)]
        exact ⟨HorizonReversal.swappedIsometry (Kerr.equivariantIsometry P' R D _)⟩
      have hA:=kerr_signed_area_pair (S:=S) P' hzero hl ha' hb hc
      simp only [ite_eq_right (not_lt.mpr hn.le)] at hA
      refine ⟨M',T,hl,hi,he,?_,?_,?_⟩
      · change (HorizonReversal.swap M).horizonAreaLeft=_
        rw [HorizonReversal.swapped_areaLeft]
        exact (Kerr.area_right P' R D _).trans hA.1
      · change (HorizonReversal.swap M).horizonAreaRight=_
        rw [HorizonReversal.swapped_areaRight]
        exact (Kerr.area_left P' R D _).trans hA.2
      · exact C.raw_kerr_negative_agrees P' R D hd hn hl hJ' hM ha' hm hb hc T
    · obtain ⟨R⟩:=radialClock_exists P
      obtain ⟨D⟩:=Kerr.angleClock_exists P
      let M:=Kerr.realized P R D (Kerr.model_einstein P R D)
      obtain ⟨T⟩:=globalTwist_exists M
      have he:EquatorialRegular M T:=Kerr.equatorialRegular P R D _ T
      have hi:S.SignedModelAt d M := by
        refine Or.inr ⟨hzero,P,hmatch,?_⟩
        rw [ite_eq_left hp]
        exact ⟨Kerr.equivariantIsometry P R D _⟩
      have ha':P.a^2=(S.signedAngular d)^2 := congrArg (fun a:ℝ=>a^2) ha
      have hA:=kerr_signed_area_pair (S:=S) P hzero hl ha' hb hc
      simp only [ite_eq_left hp] at hA
      refine ⟨M,T,hl,hi,he,?_,?_,?_⟩
      · exact (Kerr.area_left P R D _).trans hA.1
      · exact (Kerr.area_right P R D _).trans hA.2
      · exact C.raw_kerr_positive_agrees P R D hd hp hl hJ hM ha' hm hb hc T

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches.SeparationInverse.CurveClockFamily
end

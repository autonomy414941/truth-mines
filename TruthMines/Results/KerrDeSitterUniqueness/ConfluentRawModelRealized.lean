/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentRawModelAgreement
import Mathlib.Tactic

/-! The entire signed interval is realized by genuine solutions of the
frozen Einstein equations. The left and right areas are the actual
native horizon areas, ordered by the sign of d. -/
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

theorem kerr_signed_area_pair (P:SubextremalKerrDeSitterParams)
    {d:ℝ} (hne:d≠0) (hl:P.Λ=Λ) (ha:P.a^2=(S.signedAngular d)^2)
    (hb:P.r_b=S.signedMidpoint d-|d|) (hc:P.r_c=S.signedMidpoint d+|d|) :
    (if 0<d then P.blackHoleArea else P.cosmologicalArea)=4*π*S.leftAreaRadius d ∧
    (if 0<d then P.cosmologicalArea else P.blackHoleArea)=4*π*S.leftAreaRadius (-d) := by
  have hmid: S.signedMidpoint (-d)=S.signedMidpoint d := (S.signed_curves_even d).2.1
  have hspin: S.signedAngular (-d)=S.signedAngular d := (S.signed_curves_even d).2.2.2.1
  rcases lt_or_gt_of_ne hne with hn|hp
  · simp only [ite_eq_right (not_lt.mpr hn.le),SubextremalKerrDeSitterParams.cosmologicalArea,
      SubextremalKerrDeSitterParams.blackHoleArea,SeparationInverse.leftAreaRadius,kdsXiScalar,
      hl,ha,hb,hc,hmid,hspin,abs_of_neg hn]
    constructor <;> ring
  · simp only [ite_eq_left hp,SubextremalKerrDeSitterParams.cosmologicalArea,
      SubextremalKerrDeSitterParams.blackHoleArea,SeparationInverse.leftAreaRadius,kdsXiScalar,
      hl,ha,hb,hc,hmid,hspin,abs_of_pos hp]
    constructor <;> ring

theorem nariai_signed_area (Q:KerrNariaiParams)
    (hl:Q.Λ=Λ) (hJ:Q.komarAngularMomentum=|J|) :
    Q.horizonArea=4*π*S.leftAreaRadius 0 := by
  rw [S.leftAreaRadius_zero,K.nariai_upper_area Q hl hJ]
  unfold KerrNariaiParams.horizonArea
  rw [hl]
  ring

theorem actual_signed_model_realized {d:ℝ} (hd:d∈B.signedDomain) :
    ∃ R:Space,∃ T:GlobalTwist R,
    R.Λ=Λ ∧ IsModel R ∧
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
      obtain ⟨T⟩:=globalTwist_exists M'
      refine ⟨M',T,hl,Or.inr ⟨Q,⟨HorizonReversal.swappedIsometry (Nariai.equivariantIsometry Q D _)⟩⟩,?_,?_,?_⟩
      · change (HorizonReversal.swap M).horizonAreaLeft=_
        rw [HorizonReversal.swapped_areaLeft]
        exact (Nariai.area_right Q D _).trans hA
      · change (HorizonReversal.swap M).horizonAreaRight=_
        rw [HorizonReversal.swapped_areaRight,neg_zero]
        exact (Nariai.area_left Q D _).trans hA
      · exact C.raw_nariai_negative_agrees Q D hl hJ hn T
    · obtain ⟨T⟩:=globalTwist_exists M
      refine ⟨M,T,hl,Or.inr ⟨Q,⟨Nariai.equivariantIsometry Q D _⟩⟩,?_,?_,?_⟩
      · exact (Nariai.area_left Q D _).trans hA
      · rw [neg_zero]
        exact (Nariai.area_right Q D _).trans hA
      · exact C.raw_nariai_positive_agrees Q D hl hJ hp T
  · obtain ⟨P,hl,hJ,hM,ha,hm,hb,hc⟩:=S.signed_model_at hd hzero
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
      obtain ⟨T⟩:=globalTwist_exists M'
      have hA:=kerr_signed_area_pair (S:=S) P' hzero hl ha' hb hc
      simp only [ite_eq_right (not_lt.mpr hn.le)] at hA
      refine ⟨M',T,hl,Or.inl ⟨P',⟨HorizonReversal.swappedIsometry (Kerr.equivariantIsometry P' R D _)⟩⟩,?_,?_,?_⟩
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
      have ha':P.a^2=(S.signedAngular d)^2 := congrArg (fun a:ℝ=>a^2) ha
      have hA:=kerr_signed_area_pair (S:=S) P hzero hl ha' hb hc
      simp only [ite_eq_left hp] at hA
      refine ⟨M,T,hl,Or.inl ⟨P,⟨Kerr.equivariantIsometry P R D _⟩⟩,?_,?_,?_⟩
      · exact (Kerr.area_left P R D _).trans hA.1
      · exact (Kerr.area_right P R D _).trans hA.2
      · exact C.raw_kerr_positive_agrees P R D hd hp hl hJ hM ha' hm hb hc T

theorem rawFields_reflected {d:ℝ} (hd:d∈B.signedDomain) (i:Fin 4) :
    IsReflectedEven2D (fun p=>C.rawFields i (d,p)) := by
  obtain ⟨R,T,_,_,_,_,h⟩:=C.actual_signed_model_realized hd
  exact C.raw_agreement_reflected h i

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches.SeparationInverse.CurveClockFamily
end

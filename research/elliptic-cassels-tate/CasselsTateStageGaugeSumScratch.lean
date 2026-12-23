import CasselsTateGaugeResidueScratch
import CasselsTateSecondRepresentativeScratch
import CasselsTateActualValueScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateStageGaugeSumScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsGeometricLocalResidualScratch
open CasselsTateGaugeTranslationScratch CasselsTateFiniteGaugeScalarScratch
open CasselsTateNativeGaugeTransportScratch CasselsTateGaugeResidueScratch
open CasselsTateSameStagePairingScratch CasselsTateSameStageRightScratch
open CasselsTateRightAdditivityScratch CasselsTateSecondRepresentativeScratch
open CasselsTateNativeResidualFamilyScratch CasselsTateNativeScalarSubtractionScratch
open CasselsTateActualScalarChoicesScratch CasselsTateActualValueScratch
open CasselsGlobalBrauerReciprocityScratch CasselsTateCoherentArchLiftScratch
open CasselsRelativeLocalCharacterScratch CasselsRationalCircleTorsionScratch
open scoped Classical BigOperators
attribute [local instance] completionAlg qbAlg

section Scalar

variable {K F T : Type} [Field K] [Field F] [Field T]
variable [Algebra K F] [IsGalois K F] [Algebra K T] [IsGalois K T] [IsAlgClosed T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "G" => Gal(F/K)

theorem globalGauge_scalarDifference (ν : F →ₐ[K] T)
    (a b : PointCocycle W (MonoidHom.id G)) (Q : (W.baseChange F).Point) :
    let a' := translatedCocycle W (MonoidHom.id G) a Q
    ∀ (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a))
      (f' : cocycles₂ (twistUnitRep W (MonoidHom.id G) a')) (t t' : G → G → Fˣ),
      IsCorrectedLine W a b f t → IsCorrectedLine W a' b f' t' →
      ∃ x : relativeH2 K F, IsGlobalScalarDifference W a' (translatedLineCocycle W a Q f) f' x := by
  intro a' f f' t t' hf hf'
  obtain ⟨x,hx⟩ := finite_gauge_corrected_class W ν a b Q f f' t t' hf hf'
  let B := twistUnitRep W (MonoidHom.id G) a'
  let d := translatedLineCocycle W a Q f
  let P := H2π B
  have h : P (f'-d) = P f' - P d := P.hom.map_sub _ _
  exact ⟨x,h.symm.trans hx.symm⟩

end Scalar

section Evaluation

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (W : WeierstrassCurve K) [W.IsElliptic] (j : K ≤ L) [(GKrel K L).Normal]

private theorem translatedLine_residualFamily
    (r : NativeScalarFamily j (coherentArchLift j)) :
    letI := incAlg j
    letI := galoisRel j
    let G := Gal(L/K)
    ∀ (a : PointCocycle W.toAffine (MonoidHom.id G)) (Q : (W.toAffine.baseChange L).Point),
      ∀ (f : cocycles₂ (twistUnitRep W.toAffine (MonoidHom.id G) a)),
        IsResidualFamily j (coherentArchLift j) W.toAffine a f r →
        IsResidualFamily j (coherentArchLift j) W.toAffine
          (translatedCocycle W.toAffine (MonoidHom.id G) a Q)
          (translatedLineCocycle W.toAffine a Q f) r := by
  letI := incAlg j
  letI := galoisRel j
  intro G a Q f hf
  intro v
  exact residualAt_translatedLine W.toAffine (nativeUpperPlace j (coherentArchLift j) v)
    a Q f (r v) (hf v)

set_option maxHeartbeats 280000 in
theorem first_translation_value_independent (v v' : rationalModIntegers) :
    letI := incAlg j
    letI := galoisRel j
    let G := Gal(L/K)
    ∀ (a b : PointCocycle W.toAffine (MonoidHom.id G)) (Q : (W.toAffine.baseChange L).Point),
      let a' := translatedCocycle W.toAffine (MonoidHom.id G) a Q
      (∀ w : Place L, hasLocalTwistedPoint W.toAffine a' w) →
      IsLineValue W j v a b → IsLineValue W j v' a' b → v' = v := by
  letI := incAlg j
  letI := galoisRel j
  letI := tower_qb j
  letI : IsGalois K qbar := IsGalois.tower_top_of_isGalois ℚ _ _
  intro G a b Q a' ha h h'
  obtain ⟨f,t,r,hf,hr,er⟩ := h
  obtain ⟨f',t',s,hf',hs,es⟩ := h'
  let ν := IsScalarTower.toAlgHom K L qbar
  let lift := coherentArchLift j
  let d := translatedLineCocycle W.toAffine a Q f
  have hd := translatedLine_residualFamily W j r a Q f hr
  obtain ⟨x,hx⟩ := globalGauge_scalarDifference W.toAffine ν a b Q f f' t t' hf hf'
  have e := actual_residual_sum_unchanged_by_scalar j lift W.toAffine r s x a' d f' hx ha hd hs
  exact es.symm.trans (e.trans er)

set_option maxHeartbeats 300000 in
theorem second_translation_value_independent (v v' w₀ : rationalModIntegers) :
    letI := incAlg j
    letI := galoisRel j
    let G := Gal(L/K)
    ∀ (a b : PointCocycle W.toAffine (MonoidHom.id G)) (Q : (W.toAffine.baseChange L).Point),
      let b' := translatedCocycle W.toAffine (MonoidHom.id G) b Q
      let q := pointCoboundary W.toAffine (MonoidHom.id G) Q
      (∀ w : Place L, hasLocalTwistedPoint W.toAffine a w) →
      IsLineValue W j v a b → IsLineValue W j v' a b' → IsLineValue W j w₀ a q → v' = v := by
  letI := incAlg j
  letI := galoisRel j
  intro G a b Q b' q ha h h' hq
  obtain ⟨f,t,r,hf,hr,er⟩ := h
  obtain ⟨f',t',s,hf',hs,es⟩ := h'
  obtain ⟨fq,tq,rq,hfq,hrq,eq⟩ := hq
  let lift := coherentArchLift j
  have e : addPointCocycle W.toAffine (MonoidHom.id G) b q = b' :=
    add_pointCoboundary W.toAffine (MonoidHom.id G) b Q
  have ht : IsCorrectedLine W.toAffine a (addPointCocycle W.toAffine (MonoidHom.id G) b q) f' t' :=
    e.symm ▸ hf'
  have eRight := corrected_right_lineSum_add W.toAffine j lift s r rq a b q ha f' f fq t' t tq ht hf hfq hs hr hrq
  have eZero := corrected_second_coboundary_zero W.toAffine j lift rq a q Q ha
    (pointCoboundary_fixed W.toAffine (MonoidHom.id G) Q) fq tq hfq hrq
  rw [eZero,add_zero] at eRight
  exact es.symm.trans (eRight.trans er)

end Evaluation

#print axioms first_translation_value_independent
#print axioms second_translation_value_independent

end CasselsTateStageGaugeSumScratch

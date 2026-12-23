import CasselsTateStagePointTowerScratch
import CasselsTateActualValueScratch
import CasselsTateSecondRepresentativeScratch
import CasselsTateFiniteGaugeScalarScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateFurtherEvaluationScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsTateActualValueScratch CasselsTateActualShaResiduesScratch
open CasselsActualShaLineWitnessScratch CasselsCasselsTateScalarObstructionScratch
open CasselsCorrectedLineCocycleScratch CasselsTateStagePointTowerScratch
open CasselsTateCoherentArchLiftScratch CasselsTateSameStagePairingScratch
open CasselsTateGaugeTranslationScratch CasselsTateFiniteGaugeScalarScratch
open CasselsTateSecondRepresentativeScratch CasselsTateRightAdditivityScratch
open CasselsRationalCircleTorsionScratch
open scoped Classical WeierstrassCurve.Affine

section ExtendOps

variable {K C T : Type} [Field K] [Field C] [Field T]
variable [NumberField K] [NumberField C] [NumberField T]
variable [Algebra K C] [Algebra C T] [Algebra K T] [IsScalarTower K C T]
variable [IsGalois K C] [IsGalois K T] [IsGalois C T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]

theorem extend_translate (a : PointCocycle W (MonoidHom.id Gal(C/K)))
    (R : (W.baseChange C).Point) :
    extendPointCocycle (K := K) (C := C) (T := T) W (translatedCocycle W (MonoidHom.id Gal(C/K)) a R) =
      translatedCocycle W (MonoidHom.id Gal(T/K))
        (extendPointCocycle (K := K) (C := C) (T := T) W a)
        (Point.map (W' := W) (coefficientInclusion (K := K) (C := C) (T := T)) R) :=
  translatedCocycle_push W (MonoidHom.id Gal(C/K)) (MonoidHom.id Gal(T/K))
    (quotient (K := K) (C := C) (T := T)) (coefficientInclusion (K := K) (C := C) (T := T))
    (quotient_commutes (K := K) (C := C) (T := T)) a R

theorem extend_zero :
    extendPointCocycle (K := K) (C := C) (T := T) W (zeroPointCocycle W (MonoidHom.id Gal(C/K))) =
      zeroPointCocycle W (MonoidHom.id Gal(T/K)) := by
  change PointCocycle.mk _ _ = PointCocycle.mk _ _
  congr 1

theorem extend_pointCoboundary (R : (W.baseChange C).Point) :
    extendPointCocycle (K := K) (C := C) (T := T) W (pointCoboundary W (MonoidHom.id Gal(C/K)) R) =
      pointCoboundary W (MonoidHom.id Gal(T/K))
        (Point.map (W' := W) (coefficientInclusion (K := K) (C := C) (T := T)) R) := by
  unfold pointCoboundary
  rw [extend_translate,extend_zero]

theorem extend_add (a b : PointCocycle W (MonoidHom.id Gal(C/K))) :
    extendPointCocycle (K := K) (C := C) (T := T) W (addPointCocycle W (MonoidHom.id Gal(C/K)) a b) =
      addPointCocycle W (MonoidHom.id Gal(T/K))
        (extendPointCocycle (K := K) (C := C) (T := T) W a)
        (extendPointCocycle (K := K) (C := C) (T := T) W b) := by
  let q := quotient (K := K) (C := C) (T := T)
  let i := Point.map (W' := W) (coefficientInclusion (K := K) (C := C) (T := T))
  have h (g : Gal(T/K)) : i (a.toFun (q g) + b.toFun (q g)) = i (a.toFun (q g)) + i (b.toFun (q g)) :=
    i.map_add _ _
  cases a
  cases b
  change PointCocycle.mk _ _ = PointCocycle.mk _ _
  congr 1
  exact funext h

end ExtendOps

section Further

variable {K C : IntermediateField ℚ ℂ} [NumberField K] [NumberField C]
variable (W : WeierstrassCurve K) [W.IsElliptic] (j : K ≤ C) [(GKrel K C).Normal]

/-- Any pair of everywhere locally trivial actual point torsors
can be evaluated at a larger stage, with no hypothesis of trivial
global H³ and no bound on torsion order. -/
theorem exists_further_line_value :
    letI := incAlg j
    letI := galoisRel j
    ∀ a b : PointCocycle W.toAffine (MonoidHom.id Gal(C/K)),
      (∀ w : Place C, hasLocalTwistedPoint W.toAffine a w ∧ hasLocalTwistedPoint W.toAffine b w) →
      ∃ T : IntermediateField ℚ ℂ, ∃ hT : NumberField T, ∃ k : C ≤ T,
        ∃ hn : (GKrel K (T : IntermediateField ℚ ℂ)).Normal,
          letI := hT
          letI := hn
          letI := incAlg k
          letI := incAlg (j.trans k)
          letI := tower_inc j k
          letI := galoisRel (j.trans k)
          letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
          ∃ v : rationalModIntegers,
            IsLineValue W (j.trans k) v
              (extendPointCocycle (K := K) (C := C) (T := T) W.toAffine a)
              (extendPointCocycle (K := K) (C := C) (T := T) W.toAffine b) := by
  letI := incAlg j
  letI := galoisRel j
  intro a b hp
  obtain ⟨χ,hχ⟩ := exists_corrected_line_on_cyclic_compositum W.toAffine j a b
    (fun w => (hp w).1)
  let T := (χ.baseChange j).H
  let k : C ≤ T := (χ.baseChange j).le_H
  letI := incAlg k
  letI := incAlg (j.trans k)
  letI := tower_inc j k
  letI := auxiliaryNormal j χ
  letI := galoisRel (j.trans k)
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  let a' := extendPointCocycle (K := K) (C := C) (T := T) W.toAffine a
  let b' := extendPointCocycle (K := K) (C := C) (T := T) W.toAffine b
  let t := coherentArchLift (j.trans k)
  have hP (w : Place T) : hasLocalTwistedPoint W.toAffine a' w ∧ hasLocalTwistedPoint W.toAffine b' w :=
    ⟨localPoint_of_inflation (u := w) W.toAffine a (hp _).1,localPoint_of_inflation (u := w) W.toAffine b (hp _).2⟩
  obtain ⟨f,c,r,hf,hr,_⟩ := HasCorrectedLine.finiteLineEvaluation W.toAffine (j.trans k) t a' b' hP hχ
  exact ⟨T,inferInstance,k,inferInstance,lineSum (j.trans k) t r,f,c,r,hf,hr,rfl⟩

#print axioms exists_further_line_value

end Further

end CasselsTateFurtherEvaluationScratch

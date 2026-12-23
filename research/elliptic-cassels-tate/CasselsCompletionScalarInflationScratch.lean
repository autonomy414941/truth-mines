import CasselsActualCompletionLineClassScratch
import CasselsAbsoluteH2ClosureModelScratch

set_option autoImplicit false
noncomputable section

namespace CasselsCompletionScalarInflationScratch

open TruthMines.Core.NumberTheory.Arith
open CasselsWeierstrassCompletionTwistScratch CasselsPlaceEmbeddingComparisonScratch
open CasselsGeometricLocalResidualScratch CasselsRelativeLocalCharacterScratch
open CasselsRelativeH2FieldTransportScratch CasselsAbsoluteStageInflationNaturalityScratch
open CasselsAbsoluteFiniteH2InflationScratch CasselsFiniteNativeGlueScratch
open CasselsAbsoluteH2ClosureModelScratch
open CategoryTheory Rep groupCohomology IntermediateField MulAction

variable {K C : Type} [Field K] [NumberField K] [Field C] [NumberField C]
variable [Algebra K C] [IsGalois K C]
variable {v : Place K} {w : Place C} (hw : w.comap (algebraMap K C) = v)
local notation "Fv" => v.Completion
local notation "Ew" => w.Completion
local notation "T" => AlgebraicClosure Fv
local notation "D" => stabilizer Gal(C/K) w

abbrev placeScalarSource :=
  letI := completionAlg (K := K) w
  H2 (scalarUnitRep (completionAutHom (K := K) w))

/-- The relative Brauer class furnished by the decomposition group
is on the native field units of the actual completion extension. -/
def completionScalarTransport :
    letI := Place.mapAlgebra (algebraMap K C) hw
    placeScalarSource (K := K) (w := w) ≅ relativeH2 Fv Ew :=
  letI := completionAlg (K := K) w
  letI := Place.mapAlgebra (algebraMap K C) hw
  letI := Place.mapAlgebra_isGalois hw
  groupCohomology.mapIso (Place.stabilizerEquiv hw)
    (LinearEquiv.refl ℤ (Additive Ewˣ)) (by
      intro s
      apply LinearMap.ext
      intro u
      apply congrArg Additive.ofMul
      apply Units.ext
      change completionAutHom w s (show Additive Ewˣ from u).toMul.val =
        Place.stabilizerEquiv hw s (show Additive Ewˣ from u).toMul.val
      exact (Place.stabilizerEquiv_apply hw s _).symm) 2

/-- The finite completion field is represented by its actual image
in the fixed absolute completion, not an abstract Galois stage of
the same degree. -/
def actualCompletionStage : FiniteGaloisIntermediateField Fv T :=
  letI := Place.mapAlgebra (algebraMap K C) hw
  letI := Place.mapAlgebra_finite (algebraMap K C) hw
  letI := Place.mapAlgebra_isGalois hw
  let j := upperCompletionEmbedding hw
  let e := AlgEquiv.ofInjectiveField j
  { toIntermediateField := j.fieldRange
    finiteDimensional := FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
    isGalois := IsGalois.of_algEquiv e }

abbrev completionStageIso :
    letI := Place.mapAlgebra (algebraMap K C) hw
    Ew ≃ₐ[Fv] actualCompletionStage hw :=
  letI := Place.mapAlgebra (algebraMap K C) hw
  AlgEquiv.ofInjectiveField (upperCompletionEmbedding hw)

/-- Inflation of the actual scalar preimage to the ordinary
continuous absolute Brauer type of the lower completion. -/
def completionAbsoluteInflation :
    placeScalarSource (K := K) (w := w) →ₗ[ℤ] continuousCohomology 2 (AbsoluteUnitTop Fv) :=
  letI := Place.mapAlgebra (algebraMap K C) hw
  (stageH2Inflation (actualCompletionStage hw)).comp
    ((relativeH2FieldIso (completionStageIso hw)).hom.hom.comp (completionScalarTransport hw).hom.hom)

theorem completionAbsoluteInflation_injective :
    Function.Injective (completionAbsoluteInflation hw) := by
  letI := Place.mapAlgebra (algebraMap K C) hw
  exact (stageH2Inflation_injective (actualCompletionStage hw)).comp
    ((relativeH2FieldIso (completionStageIso hw)).toLinearEquiv.injective.comp
      (completionScalarTransport hw).toLinearEquiv.injective)

#print axioms completionAbsoluteInflation
#print axioms completionAbsoluteInflation_injective

end CasselsCompletionScalarInflationScratch

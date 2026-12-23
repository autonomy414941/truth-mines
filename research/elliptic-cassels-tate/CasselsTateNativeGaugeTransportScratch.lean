import CasselsTateFiniteGaugeScalarScratch
import CasselsTateNativeResidualFamilyScratch
import CasselsNativeLineScalarNaturalityScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateNativeGaugeTransportScratch

open TruthMines.Core.NumberTheory.Arith
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsWeierstrassFunctionFieldMapScratch CasselsWeierstrassAnyTranslationScratch
open CasselsWeierstrassAnyTranslationNaturalityScratch
open CasselsTateGaugeTranslationScratch CasselsTateFiniteGaugeScalarScratch
open CasselsActualCompletionLineClassScratch CasselsGeometricLocalResidualScratch
open CasselsTateNativeResidualFamilyScratch CasselsCompletionScalarInflationScratch
open CasselsNativeLineScalarNaturalityScratch
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic] (w : Place L)
variable (a : PointCocycle W (MonoidHom.id Gal(L/K))) (Q : (W.baseChange L).Point)

attribute [local instance] completionAlg
local notation "G" => Gal(L/K)
local notation "D" => stabilizer G w
local notation "j" => (completionInclusion (K := K) w)
local notation "σ" => (completionAutHom (K := K) w)
local notation "Qw" => (Point.map (W' := W) j Q)
local notation "aw" => (localCocycle W a w)
local notation "a'" => (translatedCocycle W (MonoidHom.id G) a Q)
local notation "aw'" => (localCocycle W a' w)

theorem localized_translatedCocycle :
    aw' = translatedCocycle W σ aw Qw :=
  translatedCocycle_push W (MonoidHom.id G) σ (stabilizer G w).subtype
    j (completionInclusion_equivariant (K := K) w) a Q

/-- Translate by the actual point of the original upper completion,
with the resultant true localized twisted coefficient action. -/
def localTranslationCoeff :
    twistUnitRep W σ aw ⟶ twistUnitRep W σ aw' :=
  Rep.ofHom ⟨(Units.map (translationHom (W.baseChange w.Completion) (-Qw)).toRingHom.toMonoidHom).toAdditive.toIntLinearMap,
    fun g => by
      apply LinearMap.ext
      intro x
      apply congrArg Additive.ofMul
      apply Units.ext
      have h := translated_twistMap W σ aw Qw g (show Additive (W.baseChange w.Completion).FunctionFieldˣ from x).toMul.val
      rw [← localized_translatedCocycle W w a Q] at h
      exact h⟩

theorem completion_translate_H2_square :
    groupCohomology.map (MonoidHom.id G) (translatedTwistCoefficient W (MonoidHom.id G) a Q) 2 ≫
      groupCohomology.map (stabilizer G w).subtype (completionLineCoeff W w a') 2 =
    groupCohomology.map (stabilizer G w).subtype (completionLineCoeff W w a) 2 ≫
      groupCohomology.map (MonoidHom.id D) (localTranslationCoeff W w a Q) 2 := by
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · ext g
    rfl
  · apply LinearMap.ext
    intro x
    apply congrArg Additive.ofMul
    apply Units.ext
    let f := (show Additive (W.baseChange L).FunctionFieldˣ from x).toMul.val
    change functionFieldMap W j (translationHom (W.baseChange L) (-Q) f) =
      translationHom (W.baseChange w.Completion) (-Qw) (functionFieldMap W j f)
    have h := DFunLike.congr_fun (functionFieldMap_translation W j (-Q)) f
    rw [map_neg] at h
    exact h

private theorem localTranslation_scalar_coefficient :
    scalarCoefficient W σ aw ≫ localTranslationCoeff W w a Q =
      scalarCoefficient W σ aw' := by
  apply Rep.hom_ext
  apply DFunLike.ext
  intro x
  exact congrArg Additive.ofMul (Units.ext
    ((translationHom (W.baseChange w.Completion) (-Qw)).commutes
      (show Additive w.Completionˣ from x).toMul.val))

theorem localTranslation_scalar_square :
    (groupCohomology.functor ℤ D 2).map (scalarCoefficient W σ aw) ≫
      (groupCohomology.functor ℤ D 2).map (localTranslationCoeff W w a Q) =
    (groupCohomology.functor ℤ D 2).map (scalarCoefficient W σ aw') := by
  rw [← Functor.map_comp,localTranslation_scalar_coefficient]

def translatedLineCocycle (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) :
    cocycles₂ (twistUnitRep W (MonoidHom.id G) a') :=
  mapCocycles₂ (MonoidHom.id G) (translatedTwistCoefficient W (MonoidHom.id G) a Q) f

#print axioms completion_translate_H2_square
#print axioms localTranslation_scalar_square

end CasselsTateNativeGaugeTransportScratch

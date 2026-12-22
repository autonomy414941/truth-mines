import CasselsRelativeLocalCharacterScratch
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

open CategoryTheory Rep groupCohomology IntermediateField
open CasselsRelativeLocalCharacterScratch

set_option autoImplicit false
noncomputable section

namespace CasselsRelativeH2FieldTransportScratch

variable {K U V : Type} [Field K] [Field U] [Field V] [Algebra K U] [Algebra K V]

/-- Transport actual finite field-unit cohomology along an algebra
equivalence, by the native conjugation and unit equivalence. -/
def relativeH2FieldIso (e : U ≃ₐ[K] V) : relativeH2 K U ≅ relativeH2 K V :=
  let a := (Units.mapEquiv e.toMulEquiv).toAdditive.toIntLinearEquiv
  groupCohomology.mapIso e.autCongr a (by
    intro s
    apply LinearMap.ext
    intro x
    apply congrArg Additive.ofMul
    apply Units.ext
    change e (s x.toMul.val) = (e.autCongr s) (e x.toMul.val)
    simp only [AlgEquiv.autCongr_apply,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]) 2

/-- Moving the ambient algebraic-closure model moves the actual
intermediate field, rather than choosing an unrelated finite extension. -/
def transportGaloisStage (e : U ≃ₐ[K] V) (E : FiniteGaloisIntermediateField K U) :
    FiniteGaloisIntermediateField K V where
  toIntermediateField := E.toIntermediateField.map e.toAlgHom
  finiteDimensional := FiniteDimensional.of_injective
    (E.toIntermediateField.equivMap e.toAlgHom).symm.toLinearMap
    (E.toIntermediateField.equivMap e.toAlgHom).symm.toLinearEquiv.injective
  isGalois := IsGalois.of_algEquiv (E.toIntermediateField.equivMap e.toAlgHom)

abbrev transportedStageH2Iso (e : U ≃ₐ[K] V) (E : FiniteGaloisIntermediateField K U) :
    relativeH2 K E ≅ relativeH2 K (transportGaloisStage e E) :=
  relativeH2FieldIso (E.toIntermediateField.equivMap e.toAlgHom)

theorem transportGaloisStage_mono (e : U ≃ₐ[K] V) {E W : FiniteGaloisIntermediateField K U}
    (h : E.toIntermediateField ≤ W.toIntermediateField) :
    (transportGaloisStage e E).toIntermediateField ≤ (transportGaloisStage e W).toIntermediateField :=
  IntermediateField.map_mono e.toAlgHom h

#print axioms transportedStageH2Iso
#print axioms transportGaloisStage_mono

end CasselsRelativeH2FieldTransportScratch

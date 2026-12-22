import CasselsAbsoluteStageInflationNaturalityScratch
import CasselsH2FieldTransportInflationScratch

open CategoryTheory Rep groupCohomology IntermediateField
open CasselsRelativeLocalCharacterScratch CasselsRelativeH2FieldTransportScratch
open CasselsH2ActualGaloisTowerScratch CasselsH2FieldTransportInflationScratch
open CasselsFiniteNativeGlueScratch CasselsAbsoluteFiniteH2RepresentationScratch
open CasselsAbsoluteFiniteH2InflationScratch CasselsAbsoluteStageInflationNaturalityScratch

set_option autoImplicit false
noncomputable section

namespace CasselsAbsoluteH2ClosureModelScratch

variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
variable (e : Ω ≃ₐ[K] AlgebraicClosure K)

/-- Real finite-stage inflation from a chosen isomorphic model of the
algebraic closure into Mathlib's absolute continuous cohomology. -/
abbrev modelStageInflation (E : FiniteGaloisIntermediateField K Ω) :
    relativeH2 K E →ₗ[ℤ] continuousCohomology 2 (AbsoluteUnitTop K) :=
  (stageH2Inflation (transportGaloisStage e E)).comp (transportedStageH2Iso e E).hom.hom

theorem modelStageInflation_injective (E : FiniteGaloisIntermediateField K Ω) :
    Function.Injective (modelStageInflation e E) :=
  (stageH2Inflation_injective (transportGaloisStage e E)).comp
    (transportedStageH2Iso e E).toLinearEquiv.injective

/-- Finite stage inflation inside an arbitrary chosen closure model. -/
abbrev modelStageTransition {E W : FiniteGaloisIntermediateField K Ω}
    (h : E.toIntermediateField ≤ W.toIntermediateField) :
    relativeH2 K E ⟶ relativeH2 K W :=
  letI : Algebra E W := (IntermediateField.inclusion h).toAlgebra
  letI : IsScalarTower K E W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  towerInflation K E W

theorem modelStageInflation_natural {E W : FiniteGaloisIntermediateField K Ω}
    (h : E.toIntermediateField ≤ W.toIntermediateField) (a : relativeH2 K E) :
    modelStageInflation e W (modelStageTransition h a) = modelStageInflation e E a := by
  let E' := transportGaloisStage e E
  let W' := transportGaloisStage e W
  let h' : E'.toIntermediateField ≤ W'.toIntermediateField := transportGaloisStage_mono e h
  let : Algebra E W := (IntermediateField.inclusion h).toAlgebra
  let : Algebra E' W' := (IntermediateField.inclusion h').toAlgebra
  let : IsScalarTower K E W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower K E' W' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let jE : E ≃ₐ[K] E' := E.toIntermediateField.equivMap e.toAlgHom
  let jW : W ≃ₐ[K] W' := W.toIntermediateField.equivMap e.toAlgHom
  have hc (s : E) : jW (algebraMap E W s) = algebraMap E' W' (jE s) := by
    apply Subtype.ext
    change e (s : Ω) = e (s : Ω)
    rfl
  have hx := congrArg (fun m : relativeH2 K E ⟶ relativeH2 K W' => m a)
    (relativeH2FieldIso_inflation (E := E) (W := W) (E' := E') (W' := W') jE jW hc)
  change (relativeH2FieldIso jW).hom (modelStageTransition h a) =
    relativeStageH2Inflation h' ((relativeH2FieldIso jE).hom a) at hx
  change stageH2Inflation W' ((relativeH2FieldIso jW).hom (modelStageTransition h a)) =
    stageH2Inflation E' ((relativeH2FieldIso jE).hom a)
  rw [hx,stageH2Inflation_naturality h']

omit [CharZero K] in
private theorem transportGaloisStage_symm (E : Stage K) :
    transportGaloisStage e (transportGaloisStage e.symm E) = E := by
  apply FiniteGaloisIntermediateField.val_injective
  change (E.toIntermediateField.map e.symm.toAlgHom).map e.toAlgHom = E.toIntermediateField
  rw [IntermediateField.map_map]
  have he : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K (AlgebraicClosure K) :=
    AlgHom.ext e.apply_symm_apply
  rw [he,IntermediateField.map_id]

theorem modelStageInflation_cover (x : continuousCohomology 2 (AbsoluteUnitTop K)) :
    ∃ (E : FiniteGaloisIntermediateField K Ω) (a : relativeH2 K E), modelStageInflation e E a = x := by
  obtain ⟨E,a,ha⟩ := absoluteH2_exists_relative x
  let U := transportGaloisStage e.symm E
  have hE : transportGaloisStage e U = E := transportGaloisStage_symm e E
  have h (W : Stage K) (hW : W = E) : ∃ b : relativeH2 K W, stageH2Inflation W b = x := by
    subst W
    exact ⟨a,ha⟩
  obtain ⟨b,hb⟩ := h _ hE
  obtain ⟨u,hu⟩ := (transportedStageH2Iso e U).toLinearEquiv.surjective b
  refine ⟨U,u,?_⟩
  exact (congrArg (stageH2Inflation (transportGaloisStage e U)) hu).trans hb

#print axioms modelStageInflation_natural
#print axioms modelStageInflation_cover

end CasselsAbsoluteH2ClosureModelScratch

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveAlgebraicConstants
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveCoordinateDivisor
public import Mathlib.RingTheory.Algebraic.Basic

/-! # Generic points, field morphisms and birational comparison for the graph of a function
These comparisons involve the actual generic stalk, not a chosen auxiliary
abstract field or a parameterized dimension function. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Algebra
open scoped Polynomial
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
set_option backward.isDefEq.respectTransparency false

/-- The rational pullback commutes with the maps from the spectra of the
actual generic fields. -/
theorem fraction_pull_spec (f : X ⟶ Y) (hf : f (genericPoint X) = genericPoint Y) :
    Spec.map (functionFieldMapOfGeneric f hf) ≫ Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ f := by
  let h : f (genericPoint X) ⤳ genericPoint Y := (Inseparable.of_eq hf).le
  change Spec.map (Y.presheaf.stalkSpecializes h ≫ f.stalkMap (genericPoint X)) ≫ _ = _
  rw [Spec.map_comp,Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- The scalar structure on the generic fields is functorial. -/
theorem genericScalar_comp (f : X ⟶ Y) (s : Y ⟶ Spec (.of K))
    (hf : f (genericPoint X) = genericPoint Y) :
    genericScalar s ≫ functionFieldMapOfGeneric f hf = genericScalar (f ≫ s) := by
  apply Spec.map_inj.mp
  simp only [Spec.map_comp,genericScalar,specMap_stalkScalar]
  rw [← Category.assoc,fraction_pull_spec,Category.assoc]

/-- The residue field of the generic point is the actual function field
with its structural scalar map. -/
theorem generic_trdeg (s : X ⟶ Spec (.of K)) :
    letI := (genericScalar s).hom.toAlgebra
    pointTranscendenceDegree s (genericPoint X) = trdeg K X.functionField := by
  let x := genericPoint X
  let := (genericScalar s).hom.toAlgebra
  let := (pointScalar s x).hom.toAlgebra
  let r : X.functionField ⟶ X.residueField x := X.residue x
  let h := RingEquiv.ofBijective r.hom ⟨r.hom.injective,IsLocalRing.residue_surjective⟩
  have eq : genericScalar s ≫ r = pointScalar s x := by
    apply Spec.map_inj.mp
    simp [genericScalar,r,x,Scheme.fromSpecResidueField]
  let e : X.functionField ≃ₐ[K] X.residueField x := {h with
    commutes' := fun k ↦ congrArg (fun φ : CommRingCat.of K ⟶ X.residueField x ↦ φ k) eq}
  exact e.trdeg_eq.symm

/-- A case-free method to compare dimensions of two integral schemes
over the same field from a birational morphism. -/
theorem fieldDimension_birational (f : X ⟶ Y) (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType s] (hf : f (genericPoint X) = genericPoint Y)
    (hb : Function.Bijective (functionFieldMapOfGeneric f hf)) :
    (CycleDimensionFunction.ofField (f ≫ s)).dim (genericPoint X) =
    (CycleDimensionFunction.ofField s).dim (genericPoint Y) := by
  let := (genericScalar s).hom.toAlgebra
  let := (genericScalar (f ≫ s)).hom.toAlgebra
  let e : Y.functionField ≃ₐ[K] X.functionField := {
    RingEquiv.ofBijective _ hb with
    commutes' := fun k ↦ congrArg (fun φ : CommRingCat.of K ⟶ X.functionField ↦ φ k)
      (genericScalar_comp f s hf)}
  change ((pointTranscendenceDegree _ _).toNat : ℤ) = ((pointTranscendenceDegree _ _).toNat : ℤ)
  rw [generic_trdeg,generic_trdeg,e.trdeg_eq]

/-- A morphism hitting the generic point is dominant. -/
theorem dominant_of_hits_generic {S : Scheme.{u}} (f : S ⟶ Y) {x : S} (h : f x = genericPoint Y) :
    IsDominant f := by
  refine ⟨denseRange_iff_closure_range.mpr ?_⟩
  apply Set.eq_univ_of_forall
  intro y
  exact closure_mono (Set.singleton_subset_iff.mpr (h ▸ Set.mem_range_self x))
    ((genericPoint_spec Y).def.symm ▸ Set.mem_univ y)

abbrev genericSpec (X : Scheme.{u}) [IsIntegral X] := Spec X.functionField
abbrev genericMap (X : Scheme.{u}) [IsIntegral X] : genericSpec X ⟶ X :=
  X.fromSpecStalk (genericPoint X)

private instance : Subsingleton (genericSpec X) := inferInstanceAs (Subsingleton (PrimeSpectrum X.functionField))

theorem genericMap_generic : genericMap X (genericPoint (genericSpec X)) = genericPoint X := by
  rw [Subsingleton.elim (genericPoint (genericSpec X)) (IsLocalRing.closedPoint X.functionField)]
  exact Scheme.fromSpecStalk_closedPoint

instance : IsDominant (genericMap X) := dominant_of_hits_generic _ genericMap_generic

/-- Pulling a rational function back to the spectrum of the generic field is
the ordinary inclusion of that field into its own affine generic stalk. -/
theorem genericMap_pull : functionFieldMapOfGeneric (genericMap X) genericMap_generic =
    CommRingCat.ofHom (ProjectiveLine.affineInc X.functionField) := by
  apply Spec.map_inj.mp
  apply (cancel_mono (genericMap X)).mp
  rw [fraction_pull_spec]
  congr 1
  exact Spec.fromSpecStalk_eq' X.functionField _

theorem genericMap_pull_bijective :
    Function.Bijective (functionFieldMapOfGeneric (genericMap X) genericMap_generic) := by
  rw [genericMap_pull]
  exact ⟨IsFractionRing.injective X.functionField (genericSpec X).functionField,
    (IsFractionRing.surjective_iff_isField (R := X.functionField) (K := (genericSpec X).functionField)).mpr
      (Field.toIsField X.functionField)⟩

/-- A factorization of the generic point through an integral scheme with
dominant first arrow makes the projection birational, with no normality
or resolution hypothesis. -/
theorem generic_factor_birational (a : genericSpec X ⟶ Y) (p : Y ⟶ X)
    [IsDominant a] (h : a ≫ p = genericMap X) :
    ∃ hp : p (genericPoint Y) = genericPoint X, Function.Bijective (functionFieldMapOfGeneric p hp) := by
  have ha := map_generic_of_dominant a
  have hp : p (genericPoint Y) = genericPoint X := by
    rw [← ha,← Scheme.Hom.comp_apply,h,genericMap_generic]
  refine ⟨hp,⟨(functionFieldMapOfGeneric p hp).hom.injective,?_⟩⟩
  let A := functionFieldMapOfGeneric a ha
  let P := functionFieldMapOfGeneric p hp
  have hc : P ≫ A = functionFieldMapOfGeneric (genericMap X) genericMap_generic :=
    (fraction_pull_comp a p ha hp).symm.trans (field_map_congr h _ _)
  intro y
  obtain ⟨x,hx⟩ := genericMap_pull_bijective.2 (A y)
  refine ⟨x,A.hom.injective ?_⟩
  change (P ≫ A) x = A y
  rw [hc]
  exact hx

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

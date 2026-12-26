/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.DerivedAcyclicComposition

/-! Canonical acyclic-resolution computation for bounded-below
complexes. Exact injective-preserving coinduction whose
composition is exact has acyclic image on every object. -/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex DerivedCategory

namespace TruthMines.Core.CategoryTheory

set_option backward.isDefEq.respectTransparency false

section Composition

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.PreservesInjectiveObjects]
  [PreservesFiniteLimits (F ⋙ G)] [PreservesFiniteColimits (F ⋙ G)]

/-- If an exact functor preserves injectives and its composite
with a second functor is exact, every object in its image is
acyclic for the second functor. This follows from the canonical
composition comparison and the exact localization units. -/
theorem rightDerivedAcyclic_of_exactComposite (X : C) :
    RightDerivedAcyclic G (F.obj X) := by
  let L : CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C 0).obj X, 0, inferInstance⟩
  let τ := DerivedLocalization.derivedCompComparison F G
  let _ : IsIso ((F ⋙ G).rightDerivedFunctorPlusUnit.app L) := inferInstance
  let _ : IsIso (F.rightDerivedFunctorPlusUnit.app L) := inferInstance
  let _ : IsIso (τ.app (DerivedCategory.Plus.Q.obj L)) := inferInstance
  have h₁ : IsIso ((F ⋙ G).rightDerivedFunctorPlusUnit.app L ≫
      τ.app (DerivedCategory.Plus.Q.obj L)) := inferInstance
  have h := Functor.comp_natTransOfIsRightDerivedFunctorComp_app
    (DerivedLocalization.mapPlusCompIso F G)
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso C) F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit
    (F ⋙ G).rightDerivedFunctorPlusUnit L
  change (F ⋙ G).rightDerivedFunctorPlusUnit.app L ≫ τ.app (DerivedCategory.Plus.Q.obj L) = _ at h
  rw [h] at h₁
  have h₂ : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj L) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app L)) :=
    (isIso_comp_left_iff _ _).1 h₁
  have h₃ : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj L)) :=
    (isIso_comp_right_iff _ _).1 h₂
  let P := F.mapCochainComplexPlus.obj L
  have hP : ComputesRightDerived G ((HomotopyCategory.Plus.quotient D).obj P) :=
    (rightDerivedPlusUnit_isIso_iff_computes G _).1 h₃
  let e := (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app X
  let eh := (HomotopyCategory.Plus.quotientCompιIso D).app P ≪≫
    (HomotopyCategory.quotient D (.up ℤ)).mapIso e ≪≫
    eqToIso (HomotopyCategory.quotient_obj_singleFunctors_obj D 0 (F.obj X)) ≪≫
    ((HomotopyCategory.Plus.singleFunctorCompιIso D 0).app (F.obj X)).symm
  exact computesRightDerived_of_iso G ((HomotopyCategory.Plus.ι D).preimageIso eh) hP

end Composition

section Resolution

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive]

/-- A genuine degree-zero single cochain complex in the bounded-below
category of actual complexes. -/
abbrev boundedSingleZero (A : C) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj A, 0, inferInstance⟩

abbrev boundedSingleZeroMap {A B : C} (f : A ⟶ B) :
    boundedSingleZero A ⟶ boundedSingleZero B :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map f)

variable {A B : C} (K L : CochainComplex.Plus C)
    (ι : boundedSingleZero A ⟶ K) (κ : boundedSingleZero B ⟶ L)
    [QuasiIso ι.hom] [QuasiIso κ.hom]
    (hK : ∀ j, RightDerivedAcyclic F (K.obj.X j))
    (hL : ∀ j, RightDerivedAcyclic F (L.obj.X j))

/-- A bounded-below acyclic resolution computes the total right
derived functor by its actual image complex. -/
def acyclicResolutionPlusIso :
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A) ≅
      DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K) := by
  let _ : IsIso (DerivedCategory.Plus.Q.map ι) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) ι (by
      change QuasiIso ι.hom; infer_instance)
  let _ : IsIso (F.rightDerivedFunctorPlusUnit.app K) :=
    (rightDerivedPlusUnit_isIso_iff_computes F K).2
      (computesRightDerived_of_boundedBelow F K hK)
  exact F.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map ι)) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app K)).symm

/-- The comparison has the canonical augmentation as its composite
with the ordinary localization unit. -/
@[reassoc]
theorem acyclicResolutionPlusIso_hom_unit :
    (acyclicResolutionPlusIso F K ι hK).hom ≫ F.rightDerivedFunctorPlusUnit.app K =
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map ι) := by
  simp [acyclicResolutionPlusIso]

/-- Naturality with respect to an actual morphism of augmented
acyclic resolutions. -/
theorem acyclicResolutionPlusIso_natural (f : A ⟶ B) (φ : K ⟶ L)
    (h : ι ≫ φ = boundedSingleZeroMap f ≫ κ) :
    (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus).map f ≫
      (acyclicResolutionPlusIso F L κ hL).hom =
      (acyclicResolutionPlusIso F K ι hK).hom ≫
        DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map φ) := by
  let _ : IsIso (F.rightDerivedFunctorPlusUnit.app L) :=
    (rightDerivedPlusUnit_isIso_iff_computes F L).2
      (computesRightDerived_of_boundedBelow F L hL)
  apply (cancel_mono (F.rightDerivedFunctorPlusUnit.app L)).1
  rw [Category.assoc, acyclicResolutionPlusIso_hom_unit, Category.assoc]
  change F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (boundedSingleZeroMap f)) ≫
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map κ) =
    (acyclicResolutionPlusIso F K ι hK).hom ≫
      ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map φ ≫ F.rightDerivedFunctorPlusUnit.app L)
  rw [F.rightDerivedFunctorPlusUnit.naturality φ,
    ← Category.assoc, acyclicResolutionPlusIso_hom_unit]
  simp only [Functor.comp_map]
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h]

end Resolution

end TruthMines.Core.CategoryTheory

/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
The generic injective-resolution transport declarations originally in
EtaleClosedSupport are retained verbatim, with their original names.
This allows reuse by arbitrary abelian categories without importing
scheme-specific étale geometry.
-/

@[expose] public noncomputable section
open CategoryTheory Limits
namespace TruthMines.Core.Geometry.EtaleMotives.EtaleClosedSupport
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Generic
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
variable (T : C ⥤ D) [T.Additive] [T.PreservesHomology] [T.PreservesInjectiveObjects]

/-- An exact functor preserving injectives transports the actual injective resolution. -/
def mapInjectiveResolution {M : C} (I : InjectiveResolution M) :
    InjectiveResolution (T.obj M) where
  cocomplex := (T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  injective n := T.injective_obj_of_injective (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex T (.up ℕ) 0).inv.app M ≫
    (T.mapHomologicalComplex (.up ℕ)).map I.ι
  quasiIso := inferInstance

end Generic

section Resolution
open HomologicalComplex
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
variable (T : C ⥤ D) [T.Additive] [T.PreservesHomology] [T.PreservesInjectiveObjects]
variable {M N : C} (I : InjectiveResolution M) (J : InjectiveResolution N)
variable (f : M ⟶ N) (φ : I.cocomplex ⟶ J.cocomplex)
variable (hφ : I.ι ≫ φ = (CochainComplex.single₀ C).map f ≫ J.ι)

include hφ in
theorem mapInjectiveResolution_commutes :
    (mapInjectiveResolution T I).ι ≫ (T.mapHomologicalComplex (.up ℕ)).map φ =
      (CochainComplex.single₀ D).map (T.map f) ≫ (mapInjectiveResolution T J).ι := by
  simp only [mapInjectiveResolution, Category.assoc]
  rw [← Functor.map_comp, hφ, Functor.map_comp, ← Category.assoc]
  have h : (CochainComplex.single₀ D).map (T.map f) ≫
        (singleMapHomologicalComplex T (.up ℕ) 0).inv.app N =
      (singleMapHomologicalComplex T (.up ℕ) 0).inv.app M ≫
        (T.mapHomologicalComplex (.up ℕ)).map ((CochainComplex.single₀ C).map f) :=
    (singleMapHomologicalComplex T (.up ℕ) 0).inv.naturality f
  rw [← h, Category.assoc]

include hφ in
theorem mapInjectiveResolution_commutes_zero :
    (mapInjectiveResolution T I).ι.f 0 ≫ ((T.mapHomologicalComplex (.up ℕ)).map φ).f 0 =
      T.map f ≫ (mapInjectiveResolution T J).ι.f 0 :=
  congr($(mapInjectiveResolution_commutes T I J f φ hφ).f 0).trans (by simp)

end Resolution

end TruthMines.Core.Geometry.EtaleMotives.EtaleClosedSupport

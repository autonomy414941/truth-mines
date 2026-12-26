/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.DerivedExactPostcomposition
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Homology.QuasiIso

/-! An exact, injective-preserving precomposition commutes with
ordinary right derived functors, by transporting actual injective
resolutions. -/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace TruthMines.Core.CategoryTheory.DerivedExactPrecomposition

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.PreservesInjectiveObjects]
  (G : D ⥤ E) [G.Additive]

set_option backward.isDefEq.respectTransparency false

/-- Applying the actual exact functor to an injective resolution
yields an injective resolution of the image object. -/
def mapInjectiveResolution {A : C} (I : InjectiveResolution A) :
    InjectiveResolution (F.obj A) where
  cocomplex := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  injective n := F.injective_obj_of_injective inferInstance
  ι := (singleMapHomologicalComplex F (.up ℕ) 0).inv.app A ≫
    (F.mapHomologicalComplex (.up ℕ)).map I.ι

omit [EnoughInjectives C] [EnoughInjectives D] in
theorem mapInjectiveResolution_comm {A B : C} (I : InjectiveResolution A)
    (J : InjectiveResolution B) (f : A ⟶ B) (φ : I.cocomplex ⟶ J.cocomplex)
    (h : I.ι ≫ φ = (CochainComplex.single₀ C).map f ≫ J.ι) :
    (mapInjectiveResolution F I).ι ≫ (F.mapHomologicalComplex (.up ℕ)).map φ =
      (CochainComplex.single₀ D).map (F.map f) ≫ (mapInjectiveResolution F J).ι := by
  simp only [mapInjectiveResolution, Category.assoc]
  rw [← Functor.map_comp, h, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun ψ => ψ ≫ (F.mapHomologicalComplex (.up ℕ)).map J.ι)
    ((singleMapHomologicalComplex F (.up ℕ) 0).inv.naturality f).symm

/-- The native natural comparison for exact, injective-preserving
precomposition. -/
def rightDerivedExactPrecompIso (n : ℕ) :
    (F ⋙ G).rightDerived n ≅ F ⋙ G.rightDerived n :=
  NatIso.ofComponents (fun A =>
    let I := injectiveResolution A
    I.isoRightDerivedObj (F ⋙ G) n ≪≫
      ((mapInjectiveResolution F I).isoRightDerivedObj G n).symm) (by
    intro A B f
    let I := injectiveResolution A
    let J := injectiveResolution B
    let φ := InjectiveResolution.desc f J I
    have hφ : I.ι ≫ φ = (CochainComplex.single₀ C).map f ≫ J.ι :=
      InjectiveResolution.desc_commutes f J I
    have hφ₀ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 := by
      simpa only [CochainComplex.single₀_map_f_zero] using InjectiveResolution.desc_commutes_zero f J I
    have hψ := congrArg (fun ψ => HomologicalComplex.Hom.f ψ 0)
      (mapInjectiveResolution_comm F I J f φ hφ)
    have hψ₀ : (mapInjectiveResolution F I).ι.f 0 ≫
      ((F.mapHomologicalComplex (.up ℕ)).map φ).f 0 =
      F.map f ≫ (mapInjectiveResolution F J).ι.f 0 := by
      simpa only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] using hψ
    have h1 := InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ hφ₀ (F ⋙ G) n
    have h2 := InjectiveResolution.isoRightDerivedObj_inv_naturality (F.map f)
      (mapInjectiveResolution F I) (mapInjectiveResolution F J)
      ((F.mapHomologicalComplex (.up ℕ)).map φ) hψ₀ G n
    change ((F ⋙ G).rightDerived n).map f ≫
      (J.isoRightDerivedObj (F ⋙ G) n).hom ≫
        ((mapInjectiveResolution F J).isoRightDerivedObj G n).inv =
      ((I.isoRightDerivedObj (F ⋙ G) n).hom ≫
        ((mapInjectiveResolution F I).isoRightDerivedObj G n).inv) ≫
        (G.rightDerived n).map (F.map f)
    rw [reassoc_of% h1, Category.assoc, h2]
    rfl)

end TruthMines.Core.CategoryTheory.DerivedExactPrecomposition

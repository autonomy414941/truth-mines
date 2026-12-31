module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.HochschildComponentRoof
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ResolvedCapComparison

/-! # Exact transport of both legs of an actual kernel roof

Sheafification commutes with extending nonnegative chains by zero.
The comparison here is in the derived category itself, before any HKR
projection, and does not require global projectives on the scheme. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open HomologicalComplex DerivedCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
attribute [local instance] HasDerivedCategory.standard
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def derivedImageExtendedIso (K : ChainComplex C ℕ) :
    F.mapDerivedCategory.obj (Q.obj (K.extend ComplexShape.embeddingDownNat)) ≅
      Q.obj (((F.mapHomologicalComplex (.down ℕ)).obj K).extend ComplexShape.embeddingDownNat) :=
  F.mapDerivedCategoryFactors.app _ ≪≫ Q.mapIso (ResolvedCap.mapExtendIso F ComplexShape.embeddingDownNat K)

theorem derivedImageExtended_naturality {K L : ChainComplex C ℕ} (t : K ⟶ L) :
    F.mapDerivedCategory.map (Q.map (extendMap t ComplexShape.embeddingDownNat)) ≫
      (derivedImageExtendedIso F L).hom = (derivedImageExtendedIso F K).hom ≫
        Q.map (extendMap ((F.mapHomologicalComplex (.down ℕ)).map t) ComplexShape.embeddingDownNat) := by
  let e := ComplexShape.embeddingDownNat
  change _ ≫ F.mapDerivedCategoryFactors.hom.app _ ≫ Q.map _ =
    (F.mapDerivedCategoryFactors.hom.app _ ≫ Q.map _) ≫ _
  rw [← Category.assoc, F.mapDerivedCategoryFactors_hom_naturality, Category.assoc,
    ← Q.map_comp, ResolvedCap.mapExtendIso_naturality, Q.map_comp, Category.assoc]

/-- Applying F to an augmented chain map requires the standard single
object isomorphism, not an identification of its homology groups. -/
def mappedAugmentation {X : C} {K : ChainComplex C ℕ} (ε : K ⟶ (ChainComplex.single₀ C).obj X) :
    (F.mapHomologicalComplex (.down ℕ)).obj K ⟶ (ChainComplex.single₀ D).obj (F.obj X) :=
  (F.mapHomologicalComplex (.down ℕ)).map ε ≫ (singleMapHomologicalComplex F (.down ℕ) 0).hom.app X

omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
theorem extendedAugmentation_map {X : C} (K : ChainComplex C ℕ) (ε : K ⟶ (ChainComplex.single₀ C).obj X) :
    (ResolvedCap.mapExtendIso F ComplexShape.embeddingDownNat K).hom ≫
        extendedAugmentation _ (mappedAugmentation F ε) =
      (F.mapHomologicalComplex (.up ℤ)).map (extendedAugmentation K ε) ≫
        (F.mapCochainComplexSingleFunctor 0).hom.app X := by
  apply HomologicalComplex.to_single_hom_ext
  simp only [extendedAugmentation, mappedAugmentation, HomologicalComplex.comp_f,
    ResolvedCap.mapExtendIso_at F ComplexShape.embeddingDownNat K (i := 0) (i' := (0 : ℤ)) rfl,
    extendMap_f _ ComplexShape.embeddingDownNat (i := 0) (i' := (0 : ℤ)) rfl, extendSingleIso_hom_f,
    Functor.mapHomologicalComplex_map_f, Functor.mapCochainComplexSingleFunctor,
    singleMapHomologicalComplex_hom_app_self, Functor.map_comp, Functor.mapIso_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_map_assoc]

theorem derivedImageExtended_augmentation {X : C} (K : ChainComplex C ℕ) (ε : K ⟶ (ChainComplex.single₀ C).obj X) :
    F.mapDerivedCategory.map (Q.map (extendedAugmentation K ε)) ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app X =
      (derivedImageExtendedIso F K).hom ≫ Q.map (extendedAugmentation _ (mappedAugmentation F ε)) := by
  let j := F.mapDerivedCategorySingleFunctor 0
  have hj : j.hom.app X = F.mapDerivedCategoryFactors.hom.app _ ≫
      Q.map ((F.mapCochainComplexSingleFunctor 0).hom.app X) := by
    rw [← F.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app]
    exact (Iso.hom_inv_id_app_assoc F.mapDerivedCategoryFactors _ _).symm
  change _ ≫ j.hom.app X = (F.mapDerivedCategoryFactors.hom.app _ ≫ Q.map _) ≫ _
  rw [hj, ← Category.assoc, F.mapDerivedCategoryFactors_hom_naturality, Category.assoc,
    ← Q.map_comp, ← extendedAugmentation_map, Q.map_comp, Category.assoc]

omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
theorem extendedAugmentation_postcomp {X Y : C} (K : ChainComplex C ℕ)
    (ε : K ⟶ (ChainComplex.single₀ C).obj X) (g : X ⟶ Y) :
    extendedAugmentation K (ε ≫ (ChainComplex.single₀ C).map g) =
      extendedAugmentation K ε ≫ (CochainComplex.singleFunctor _ 0).map g := by
  apply HomologicalComplex.to_single_hom_ext
  simp only [extendedAugmentation, HomologicalComplex.comp_f,
    extendMap_f _ ComplexShape.embeddingDownNat (i := 0) (i' := (0 : ℤ)) rfl, extendSingleIso_hom_f,
    CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction

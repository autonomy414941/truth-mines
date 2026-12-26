/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.DerivedPlusHigherComparison
public import TruthMines.Core.CategoryTheory.DerivedAcyclicResolutionComparison

/-! Naturality of the existing comparison between ordinary higher
derived functors and the cohomology of the bounded-below total derived
functor. The comparison uses the same injective resolutions and their
genuine augmentation-compatible morphisms. -/

@[expose] public noncomputable section

open CategoryTheory Limits DerivedCategory HomologicalComplex

namespace TruthMines.Core.CategoryTheory

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive]

set_option backward.isDefEq.respectTransparency false

local notation "e" => ComplexShape.embeddingUpNat

/-- The existing comparison of extension by zero and an additive
functor is natural in genuine cochain-complex morphisms. -/
theorem mapExtendNatIso_hom_naturality {K L : CochainComplex C ℕ} (φ : K ⟶ L) :
    (F.mapHomologicalComplex (.up ℤ)).map (extendMap φ e) ≫ (mapExtendNatIso F L).hom =
      (mapExtendNatIso F K).hom ≫ extendMap ((F.mapHomologicalComplex (.up ℕ)).map φ) e := by
  ext j
  by_cases hj : ∃ i : ℕ, ComplexShape.embeddingUpNat.f i = j
  · obtain ⟨i, rfl⟩ := hj
    change F.map ((extendMap φ e).f _) ≫ (mapExtendNatXIso F L _).hom =
      (mapExtendNatXIso F K _).hom ≫
        (extendMap ((F.mapHomologicalComplex (.up ℕ)).map φ) e).f _
    rw [mapExtendNatXIso_eq F L i, mapExtendNatXIso_eq F K i,
      extendMap_f φ e rfl, extendMap_f ((F.mapHomologicalComplex (.up ℕ)).map φ) e rfl]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp,
      Category.assoc, Functor.mapHomologicalComplex_map_f, Iso.inv_hom_id_assoc]
    rw [← F.map_comp_assoc (L.extendXIso e (rfl : ComplexShape.embeddingUpNat.f i =
      ComplexShape.embeddingUpNat.f i)).inv (L.extendXIso e rfl).hom,
      Iso.inv_hom_id, F.map_id, Category.id_comp]
  · exact (F.map_isZero (K.isZero_extend_X e j (fun i hi => hj ⟨i,hi⟩))).eq_of_src _ _

section Resolution

variable {A B : C} (I : InjectiveResolution A) (J : InjectiveResolution B)


/-- Naturality of the total derived comparison on the degree-zero
object, for morphisms of actual chosen injective resolutions. -/
theorem derivedPlusResolutionIso_hom_naturality (f : A ⟶ B) (φ : InjectiveResolution.Hom I J f) :
    (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus).map f ≫
      (derivedPlusResolutionIso F J).hom =
    (derivedPlusResolutionIso F I).hom ≫ DerivedCategory.Plus.Q.map
      (F.mapCochainComplexPlus.map (ObjectProperty.homMk φ.hom' : ((InjectiveObject.ι C).mapCochainComplexPlus.obj (ordinaryInjectiveResolutionPlus I)) ⟶ ((InjectiveObject.ι C).mapCochainComplexPlus.obj (ordinaryInjectiveResolutionPlus J)))) := by
  let u : boundedSingleZero A ⟶ ((InjectiveObject.ι C).mapCochainComplexPlus.obj (ordinaryInjectiveResolutionPlus I)) := ObjectProperty.homMk I.ι'
  let v : boundedSingleZero B ⟶ ((InjectiveObject.ι C).mapCochainComplexPlus.obj (ordinaryInjectiveResolutionPlus J)) := ObjectProperty.homMk J.ι'
  let ψ : ((InjectiveObject.ι C).mapCochainComplexPlus.obj (ordinaryInjectiveResolutionPlus I)) ⟶ ((InjectiveObject.ι C).mapCochainComplexPlus.obj (ordinaryInjectiveResolutionPlus J)) := ObjectProperty.homMk φ.hom'
  have h : u ≫ ψ = boundedSingleZeroMap f ≫ v := by
    apply ObjectProperty.hom_ext
    exact φ.ι'_comp_hom'
  let _ : IsIso (F.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj (ordinaryInjectiveResolutionPlus J))) := inferInstance
  have hI := show (derivedPlusResolutionIso F I).hom ≫
      F.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj (ordinaryInjectiveResolutionPlus I)) = F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map u) by
    simp [derivedPlusResolutionIso, u]
  have hJ := show (derivedPlusResolutionIso F J).hom ≫
      F.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj (ordinaryInjectiveResolutionPlus J)) = F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map v) by
    simp [derivedPlusResolutionIso, v]
  apply (cancel_mono (F.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj (ordinaryInjectiveResolutionPlus J)))).1
  rw [Category.assoc, hJ, Category.assoc]
  change F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (boundedSingleZeroMap f)) ≫
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map v) =
      (derivedPlusResolutionIso F I).hom ≫
        ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map ψ ≫ F.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj (ordinaryInjectiveResolutionPlus J)))
  rw [F.rightDerivedFunctorPlusUnit.naturality ψ, ← Category.assoc, hI]
  simp only [Functor.comp_map]
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h]

/-- The existing cohomology-level comparison is natural under actual
coefficient maps and genuine comparison morphisms of resolutions. -/
theorem derivedPlusHigherResolutionIso_hom_naturality (f : A ⟶ B)
    (φ : InjectiveResolution.Hom I J f) (n : ℕ) :
    (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map f ≫
      (derivedPlusHigherResolutionIso F J n).hom =
    (derivedPlusHigherResolutionIso F I n).hom ≫ (F.rightDerived n).map f := by
  let H := DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  let H' := HomologicalComplex.homologyFunctor D (.up ℤ) (n : ℤ)
  let M := (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex
  let N := (F.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex
  let ψ := (F.mapHomologicalComplex (.up ℤ)).map φ.hom'
  let θ := (F.mapHomologicalComplex (.up ℕ)).map φ.hom
  have h₁ := congrArg H.map (derivedPlusResolutionIso_hom_naturality F I J f φ)
  simp only [Functor.map_comp] at h₁
  have h₂ := (DerivedCategory.homologyFunctorFactors D (n : ℤ)).hom.naturality ψ
  have h₃ := congrArg H'.map (mapExtendNatIso_hom_naturality F φ.hom)
  simp only [Functor.map_comp] at h₃
  have h₄ := extendHomologyIso_hom_naturality θ e
    (rfl : ComplexShape.embeddingUpNat.f n = (n : ℤ))
  have h₅ := InjectiveResolution.isoRightDerivedObj_inv_naturality f I J φ.hom
    (by simpa only [CochainComplex.single₀_map_f_zero] using φ.ι_f_zero_comp_hom_f_zero) F n
  simp only [derivedPlusHigherResolutionIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Functor.comp_map, Category.assoc]
  rw [reassoc_of% h₁]
  erw [reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, h₅]
  rfl

end Resolution

/-- Naturality of the canonical comparison with the usual higher
right derived functor, on all coefficient objects and maps. -/
theorem derivedPlusHigherIso_hom_naturality {A B : C} (f : A ⟶ B) (n : ℕ) :
    (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map f ≫
        (derivedPlusHigherIso F n B).hom =
      (derivedPlusHigherIso F n A).hom ≫ (F.rightDerived n).map f := by
  let I := injectiveResolution A
  let J := injectiveResolution B
  let φ : InjectiveResolution.Hom I J f :=
    ⟨InjectiveResolution.desc f J I, by
      simpa only [CochainComplex.single₀_map_f_zero] using
        InjectiveResolution.desc_commutes_zero f J I⟩
  exact derivedPlusHigherResolutionIso_hom_naturality F I J f φ n

end TruthMines.Core.CategoryTheory

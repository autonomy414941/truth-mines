/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.DerivedFunctorConnectivity
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-! Comparison between the total bounded-below derived functor on
the degree-zero embedding and the usual higher right derived functors. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DerivedCategory HomologicalComplex

namespace TruthMines.Core.CategoryTheory

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
variable (F : C ⥤ D) [F.Additive] [EnoughInjectives C]

set_option backward.isDefEq.respectTransparency false

section Extend

variable (L : CochainComplex C ℕ)

local notation "e" => ComplexShape.embeddingUpNat

/-- Degreewise comparison for the actual zero-extended complexes. -/
def mapExtendNatXIso (j : ℤ) :
    (((F.mapHomologicalComplex (.up ℤ)).obj (L.extend e)).X j) ≅
      ((((F.mapHomologicalComplex (.up ℕ)).obj L).extend e).X j) := by
  by_cases h : 0 ≤ j
  · let hi : (e).f j.toNat = j := Int.toNat_of_nonneg h
    exact F.mapIso (L.extendXIso e hi) ≪≫
      (((F.mapHomologicalComplex (.up ℕ)).obj L).extendXIso e hi).symm
  · have hn (i : ℕ) : (e).f i ≠ j := by
      change (i : ℤ) ≠ j
      omega
    have h₁ := L.isZero_extend_X e j hn
    have h₂ := ((F.mapHomologicalComplex (.up ℕ)).obj L).isZero_extend_X e j hn
    exact (F.map_isZero h₁).isoZero ≪≫ h₂.isoZero.symm

omit [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] in
theorem mapExtendNatXIso_eq (i : ℕ) :
    mapExtendNatXIso F L ((e).f i) =
      F.mapIso (L.extendXIso e (rfl : (e).f i = (e).f i)) ≪≫
      (((F.mapHomologicalComplex (.up ℕ)).obj L).extendXIso e
        (rfl : (e).f i = (e).f i)).symm := by
  unfold mapExtendNatXIso
  rw [dite_eq_left (show 0 ≤ (e).f i by change 0 ≤ (i : ℤ); omega)]

/-- Applying an additive functor commutes with the real extension by
zero from nonnegative to integer cochain complexes. -/
def mapExtendNatIso :
    (F.mapHomologicalComplex (.up ℤ)).obj (L.extend e) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj L).extend e :=
  HomologicalComplex.Hom.isoOfComponents (mapExtendNatXIso F L) (by
    intro j k hjk
    by_cases hj : ∃ i : ℕ, (e).f i = j
    · obtain ⟨i, rfl⟩ := hj
      by_cases hk : ∃ i' : ℕ, (e).f i' = k
      · obtain ⟨i', rfl⟩ := hk
        rw [mapExtendNatXIso_eq F L i, mapExtendNatXIso_eq F L i']
        change (F.mapIso (L.extendXIso e rfl) ≪≫ _).hom ≫
            (((F.mapHomologicalComplex (.up ℕ)).obj L).extend e).d _ _ =
          F.map ((L.extend e).d _ _) ≫ (F.mapIso (L.extendXIso e rfl) ≪≫ _).hom
        rw [L.extend_d_eq e rfl rfl,
          ((F.mapHomologicalComplex (.up ℕ)).obj L).extend_d_eq e rfl rfl]
        simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp,
          Category.assoc, Iso.inv_hom_id_assoc]
        rw [← F.map_comp_assoc (L.extendXIso e (rfl : (e).f i' = (e).f i')).inv
          (L.extendXIso e rfl).hom, Iso.inv_hom_id, F.map_id, Category.id_comp]
        rfl
      · exact (((F.mapHomologicalComplex (.up ℕ)).obj L).isZero_extend_X e k
          (fun i hi => hk ⟨i,hi⟩)).eq_of_tgt _ _
    · exact (F.map_isZero (L.isZero_extend_X e j
        (fun i hi => hj ⟨i,hi⟩))).eq_of_src _ _)

end Extend

section Resolution

variable {A : C} (I : InjectiveResolution A)

/-- Regard an ordinary injective resolution in its actual integer
complex, with injective terms and the lower bound zero. -/
def ordinaryInjectiveResolutionPlus : CochainComplex.Plus (InjectiveObject C) := by
  let J := HomologicalComplex.liftObjectProperty (fun X : C => Injective X) I.cochainComplex
    (fun n => inferInstanceAs (Injective (I.cochainComplex.X n)))
  refine ⟨J, 0, ?_⟩
  rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C)]
  exact inferInstanceAs (I.cochainComplex.IsStrictlyGE 0)

/-- The usual resolution computes the actual total derived functor. -/
def derivedPlusResolutionIso :
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A) ≅
      DerivedCategory.Plus.Q.obj
        (F.mapCochainComplexPlus.obj
          ((InjectiveObject.ι C).mapCochainComplexPlus.obj (ordinaryInjectiveResolutionPlus I))) := by
  let L := (InjectiveObject.ι C).mapCochainComplexPlus.obj (ordinaryInjectiveResolutionPlus I)
  let S : CochainComplex.Plus C :=
    ⟨(CochainComplex.singleFunctor C (0 : ℤ)).obj A, 0, inferInstance⟩
  let f : S ⟶ L := ObjectProperty.homMk I.ι'
  let _ : IsIso (DerivedCategory.Plus.Q.map f) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) f (by
      change QuasiIso I.ι'
      infer_instance)
  exact F.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map f)) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app L)).symm

/-- For every natural degree, the actual total right derived functor
on the single complex is the usual higher right derived functor,
via the same injective resolution. -/
def derivedPlusHigherResolutionIso (n : ℕ) :
    derivedPlusHigher F n A ≅ (F.rightDerived n).obj A := by
  let L := (InjectiveObject.ι C).mapCochainComplexPlus.obj (ordinaryInjectiveResolutionPlus I)
  let M := (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex
  exact (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).mapIso
      (derivedPlusResolutionIso F I) ≪≫
    (DerivedCategory.homologyFunctorFactors D (n : ℤ)).app M ≪≫
    (HomologicalComplex.homologyFunctor D (.up ℤ) (n : ℤ)).mapIso
      (mapExtendNatIso F I.cocomplex) ≪≫
    (((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extendHomologyIso
      ComplexShape.embeddingUpNat (rfl : ComplexShape.embeddingUpNat.f n = (n : ℤ))) ≪≫
    (I.isoRightDerivedObj F n).symm

end Resolution

/-- The two standard constructions of the higher derived object agree. -/
def derivedPlusHigherIso (n : ℕ) (A : C) :
    derivedPlusHigher F n A ≅ (F.rightDerived n).obj A :=
  derivedPlusHigherResolutionIso F (injectiveResolution A) n

end TruthMines.Core.CategoryTheory

module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ResolvedCapAction
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Finite splitting and derived functors on single-term complexes

These two category-theoretic comparisons are used together by global HKR:
finite support and zero differential yield an actual biproduct of single
complexes, and ordinary right-derived functors recover the hypercohomology
of a single object in degree zero via an actual injective resolution.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

section DerivedSingle

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

/-- The bounded below subcategory contains each actual single complex. -/
def singlePlus (M : C) (a : ℤ) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C a).obj M, a, inferInstance⟩

private abbrev upNat := ComplexShape.embeddingUpNat

private lemma upNat_preimage_of_nonneg {q : ℤ} (hq : 0 ≤ q) :
    upNat.f q.toNat = q := Int.toNat_of_nonneg hq

/-- Derived homology of actual bounded-below complexes before localization. -/
private def plusHomologyFactors (K : CochainComplex.Plus D) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D q).obj (DerivedCategory.Plus.Q.obj K) ≅
      K.obj.homology q :=
  ((DerivedCategory.homologyFunctor D q).mapIso
    ((DerivedCategory.Plus.QCompιIso D).app K)) ≪≫
      (DerivedCategory.homologyFunctorFactors D q).app K.obj

variable (F : C ⥤ D) [F.Additive] [EnoughInjectives C]

set_option backward.isDefEq.respectTransparency false in
/-- The bounded-below derived functor on degree-zero objects computes
the same groups as ordinary right derivation on the original category. -/
@[no_expose]
def rightDerivedPlusSingleIso (M : C) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D q).obj
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (singlePlus M 0))) ≅
      (if 0 ≤ q then (F.rightDerived q.toNat).obj M else (0 : D)) := by
  let I := InjectiveResolution.of M
  let K := I.cochainComplex
  have hK : K.IsStrictlyGE 0 := inferInstanceAs (I.cochainComplex.IsStrictlyGE 0)
  let Kₚ : CochainComplex.Plus C := ⟨K, 0, hK⟩
  have hinj (i : ℤ) : Injective (K.X i) := inferInstanceAs (Injective (I.cochainComplex.X i))
  let J : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty _ K hinj
  let Jₚ : CochainComplex.Plus (InjectiveObject C) :=
    ⟨J, 0, (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff J (InjectiveObject.ι C) 0).mp hK⟩
  let ι : singlePlus M 0 ⟶ Kₚ := ObjectProperty.homMk I.ι'
  have hι : CochainComplex.Plus.quasiIso C ι := by
    change QuasiIso I.ι'
    infer_instance
  haveI : IsIso (DerivedCategory.Plus.Q.map ι) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ hι
  let Jₚ' := (InjectiveObject.ι C).mapCochainComplexPlus.obj Jₚ
  let eJ : Jₚ' ≅ Kₚ := ObjectProperty.isoMk _ (Iso.refl K)
  haveI : IsIso (F.rightDerivedFunctorPlusUnit.app Jₚ') := inferInstance
  let eI := (F.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map ι))) ≪≫
    (F.rightDerivedFunctorPlus.mapIso (DerivedCategory.Plus.Q.mapIso eJ)).symm ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app Jₚ')).symm ≪≫
    DerivedCategory.Plus.Q.mapIso (F.mapCochainComplexPlus.mapIso eJ)
  let FI := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let e₂ := (DerivedCategory.Plus.homologyFunctor D q).mapIso eI ≪≫
    plusHomologyFactors (F.mapCochainComplexPlus.obj Kₚ) q ≪≫
    (HomologicalComplex.homologyFunctor D (.up ℤ) q).mapIso (ResolvedCap.mapExtendIso F upNat I.cocomplex)
  by_cases hq : 0 ≤ q
  · rw [ite_eq_left hq]
    exact e₂ ≪≫ (FI.extendHomologyIso upNat (upNat_preimage_of_nonneg hq)) ≪≫
      (I.isoRightDerivedObj F q.toNat).symm
  · rw [ite_eq_right hq]
    letI : CochainComplex.IsStrictlyGE (FI.extend upNat) 0 := by
      dsimp [upNat]; infer_instance
    exact e₂ ≪≫ (CochainComplex.isZero_of_isGE (FI.extend upNat) 0 q (lt_of_not_ge hq)).isoZero

end DerivedSingle

section FiniteSplit

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : Type*} [Category* A] [Preadditive A] [HasFiniteBiproducts A]

/-- An additive functor on bounded-below complexes carries a finitely supported
complex with zero differential to the biproduct of the images of its terms.
The complex itself is used as the bilimit vertex in the bounded-below
subcategory; there is no need to choose limits in that subcategory. -/
def mapFiniteZeroDifferentialSplit (F : CochainComplex.Plus C ⥤ A) [F.Additive]
    (Dₚ : CochainComplex.Plus C) (hd : ∀ i j, Dₚ.obj.d i j = 0)
    {J : Type*} [Fintype J] (f : J ↪ ℤ)
    (hzero : ∀ k, (¬ ∃ j, f j = k) → IsZero (Dₚ.obj.X k)) :
    F.obj Dₚ ≅ biproduct (fun j : J => F.obj (singlePlus (Dₚ.obj.X (f j)) (f j))) := by
  classical
  let D := Dₚ.obj
  let S := fun j : J => (single C (.up ℤ) (f j)).obj (D.X (f j))
  let p : ∀ j, D ⟶ S j := fun j =>
    mkHomToSingle (𝟙 (D.X (f j))) (fun i _ => by rw [hd, zero_comp])
  let i : ∀ j, S j ⟶ D := fun j =>
    mkHomFromSingle (𝟙 (D.X (f j))) (fun k _ => by rw [hd, comp_zero])
  have hp (j) (k) (hk : k ≠ f j) : (p j).f k = 0 :=
    (isZero_single_obj_X (.up ℤ) (f j) (D.X (f j)) k hk).eq_of_tgt _ _
  have hi (j) (k) (hk : k ≠ f j) : (i j).f k = 0 :=
    (isZero_single_obj_X (.up ℤ) (f j) (D.X (f j)) k hk).eq_of_src _ _
  let B : Bicone S :=
    { pt := D, π := p, ι := i
      ι_π := by
        intro j j'
        by_cases h : j = j'
        · subst j'
          rw [dite_eq_left rfl, eqToHom_refl]
          apply HomologicalComplex.hom_ext
          intro k
          by_cases hk : k = f j
          · subst k
            change (i j).f (f j) ≫ (p j).f (f j) = _
            simp [i, p]
          · exact (isZero_single_obj_X (.up ℤ) (f j) (D.X (f j)) k hk).eq_of_src _ _
        · rw [dite_eq_right h]
          apply HomologicalComplex.hom_ext
          intro k
          change (i j).f k ≫ (p j').f k = 0
          by_cases hk : k = f j
          · have h' : k ≠ f j' := fun he => h (f.injective (hk.symm.trans he))
            rw [hp j' k h', comp_zero]
          · rw [hi j k hk, zero_comp] }
  have ht : ∑ j : J, B.π j ≫ B.ι j = 𝟙 B.pt := by
    apply HomologicalComplex.hom_ext
    intro k
    by_cases hk : ∃ j, f j = k
    · obtain ⟨j, rfl⟩ := hk
      change (Hom.fAddMonoidHom (f j)) (∑ j : J, p j ≫ i j) = 𝟙 _
      rw [map_sum]
      change (∑ j' : J, (p j').f (f j) ≫ (i j').f (f j)) = 𝟙 _
      rw [Finset.sum_eq_single j]
      · simp [p, i]
      · intro j' _ hne
        have h' : f j ≠ f j' := fun he => hne (f.injective he.symm)
        rw [hp j' (f j) h', zero_comp]
      · simp
    · exact (hzero k hk).eq_of_src _ _
  let P := fun j : J => singlePlus (D.X (f j)) (f j)
  let B' : Bicone P :=
    { pt := Dₚ, π := fun j => ObjectProperty.homMk (B.π j),
      ι := fun j => ObjectProperty.homMk (B.ι j)
      ι_π := by
        intro j k
        by_cases e : j = k
        · subst k
          rw [dite_eq_left rfl, eqToHom_refl]
          apply ObjectProperty.hom_ext
          exact bicone_ι_π_self B j
        · rw [dite_eq_right e]
          apply ObjectProperty.hom_ext
          exact bicone_ι_π_ne B e }
  have ht' : ∑ j : J, B'.π j ≫ B'.ι j = 𝟙 B'.pt := by
    apply (CochainComplex.Plus.ι C).map_injective
    simp only [Functor.map_sum, Functor.map_comp]
    exact ht
  have hF : ∑ j : J, (F.mapBicone B').π j ≫ (F.mapBicone B').ι j = 𝟙 (F.mapBicone B').pt := by
    change (∑ j : J, F.map (B'.π j) ≫ F.map (B'.ι j)) = 𝟙 (F.obj B'.pt)
    simp_rw [← F.map_comp]
    rw [← F.map_sum, ht', F.map_id]
  exact (isBilimitOfTotal _ hF).isLimit.conePointUniqueUpToIso
    (biproduct.isLimit (F.obj ∘ P))

end FiniteSplit

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

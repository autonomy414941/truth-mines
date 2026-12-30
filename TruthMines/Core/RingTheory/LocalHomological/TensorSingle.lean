module

public import TruthMines.Core.RingTheory.LocalHomological.ComplexTensor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological.ComplexTensor

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape

universe u
variable {R : Type u} [CommRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev point (M : ModuleCat.{u} R) : Cpx R :=
  (HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).obj M

/-- In total degree n the tensor with a degree-zero point complex has
just one nonzero summand. -/
def pointTermProjection (K : Cpx R) (M : ModuleCat.{u} R) (n : ℤ) :
    (tensor K (point M)).X n ⟶ K.X n ⊗ M :=
  HomologicalComplex.mapBifunctorDesc (fun i j h =>
    if hj : j=0 then
      (K.XIsoOfEq (by change i+j=n at h; omega)).hom ⊗ₘ
        (singleObjXIsoOfEq (.up ℤ) 0 M j hj).hom
    else 0)

def pointTermInclusion (K : Cpx R) (M : ModuleCat.{u} R) (n : ℤ) :
    K.X n ⊗ M ⟶ (tensor K (point M)).X n :=
  (K.X n ◁ (singleObjXSelf (.up ℤ) 0 M).inv) ≫ inclusion K (point M) n 0 n (by omega)

@[reassoc (attr := simp)]
theorem inclusion_pointTermProjection (K : Cpx R) (M : ModuleCat.{u} R)
    (n i j : ℤ) (h : i+j=n) :
    inclusion K (point M) i j n h ≫ pointTermProjection K M n =
      (if hj : j=0 then
        (K.XIsoOfEq (by omega)).hom ⊗ₘ (singleObjXIsoOfEq (.up ℤ) 0 M j hj).hom
      else 0) :=
  HomologicalComplex.ι_mapBifunctorDesc _ _ _ h

/-- The exact module of degree n of the native totalization. -/
def pointTermIso (K : Cpx R) (M : ModuleCat.{u} R) (n : ℤ) :
    (tensor K (point M)).X n ≅ K.X n ⊗ M where
  hom := pointTermProjection K M n
  inv := pointTermInclusion K M n
  hom_inv_id := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    change i+j=n at h
    by_cases hj : j=0
    · subst j
      have hi : i=n := by omega
      subst i
      have he := inclusion_pointTermProjection K M n n 0 (by omega)
      rw [← Category.assoc, he, dite_eq_left rfl]
      let e := singleObjXSelf (.up ℤ) 0 M
      change (𝟙 (K.X n) ⊗ₘ e.hom) ≫ pointTermInclusion K M n = inclusion K (point M) n 0 n _ ≫ 𝟙 _
      rw [pointTermInclusion, id_tensorHom, ← whiskerLeft_comp_assoc]
      change (_ ◁ (e.hom ≫ e.inv)) ≫ _ = _
      simp
    · exact (summand_zero_right K (point M) i j
        (isZero_single_obj_X (.up ℤ) 0 M j hj)).eq_of_src _ _
  inv_hom_id := by
    rw [pointTermInclusion, Category.assoc, inclusion_pointTermProjection, dite_eq_left rfl]
    let e := singleObjXSelf (.up ℤ) 0 M
    change (K.X n ◁ e.inv) ≫ (𝟙 (K.X n) ⊗ₘ e.hom) = _
    rw [id_tensorHom, ← whiskerLeft_comp]
    simp

/-- When tensoring the differential of K with M kills that differential,
the whole tensor with the point complex has zero differential. -/
theorem pointTensor_zero_d (K : Cpx R) (M : ModuleCat.{u} R)
    (hd : ∀ i j, K.d i j ▷ M=0) (n n' : ℤ) :
    (tensor K (point M)).d n n'=0 := by
  by_cases hn : (ComplexShape.up ℤ).Rel n n'
  · apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    change i+j=n at h
    by_cases hj : j=0
    · subst j
      have hi : i=n := by omega
      subst i
      rw [HomologicalComplex.mapBifunctor.d_eq]
      simp only [Preadditive.comp_add, HomologicalComplex.mapBifunctor.ι_D₁,
        HomologicalComplex.mapBifunctor.ι_D₂, comp_zero]
      have hzero : K.d n n' ▷ (point M).X 0=0 := by
        apply (cancel_mono (K.X n' ◁ (singleObjXSelf (.up ℤ) 0 M).hom)).1
        rw [← whisker_exchange, hd, comp_zero, zero_comp]
      rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ hn _ _ (by simp)]
      rw [HomologicalComplex.mapBifunctor.d₂_eq' _ _ _ _ n
        (show (ComplexShape.up ℤ).Rel 0 1 by simp) n']
      change (_ • ((K.d n n' ▷ (point M).X 0) ≫ _) : _) + _ = _
      simp [hzero]
    · exact (summand_zero_right K (point M) i j
        (isZero_single_obj_X (.up ℤ) 0 M j hj)).eq_of_src _ _
  · exact (tensor K (point M)).shape _ _ hn

/-- Left residue tensor vanishing is equivalent to right residue tensor
vanishing, by the actual symmetric monoidal braiding. -/
theorem whiskerRight_zero_of_left {A B M : ModuleCat.{u} R} (f : A ⟶ B)
    (h : M ◁ f=0) : f ▷ M=0 := by
  apply (cancel_mono (β_ B M).hom).1
  rw [BraidedCategory.braiding_naturality_left, h, comp_zero, zero_comp]

/-- The converse of right residue tensor vanishing, by the same native symmetry. -/
theorem whiskerLeft_zero_of_right {A B M : ModuleCat.{u} R} (f : A ⟶ B)
    (h : f ▷ M=0) : M ◁ f=0 := by
  apply (cancel_mono (β_ M B).hom).1
  rw [BraidedCategory.braiding_naturality_right, zero_comp, h, comp_zero]

end TruthMines.Core.RingTheory.LocalHomological.ComplexTensor

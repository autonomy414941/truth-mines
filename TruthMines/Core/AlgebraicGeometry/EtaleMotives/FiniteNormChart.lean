/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteSchemeFieldNorm
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Affine charts for the norm pushforward formula -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FractionRing.liftAlgebra

/-- The field embedding attached to a dominant affine morphism extends the
original ring homomorphism on functions. -/
theorem affine_pull_constants {A B : CommRingCat.{u}} [IsDomain A] [IsDomain B]
    (f : A ⟶ B) [IsDominant (Spec.map f)] (a : A) :
    functionFieldMapOfGeneric (Spec.map f) (map_generic_of_dominant _) (algebraMap A (Spec A).functionField a) =
      algebraMap B (Spec B).functionField (f a) := by
  let q := genericPoint (Spec B)
  let g := Spec.map f
  have h : g.stalkMap q ((StructureSheaf.toStalk A (g q)) a) =
      (StructureSheaf.toStalk B q) (f a) := stalkMap_toStalk_apply f q a
  exact (congrArg (functionFieldMapOfGeneric g (map_generic_of_dominant g))
    (stalk_fraction_tower (g q) a).symm).trans
    ((functionFieldMapOfGeneric_algebraMap g (map_generic_of_dominant g) q _).trans
      ((congrArg ((Spec B).presheaf.stalkSpecializes
        ((genericPoint_spec (Spec B)).specializes (Set.mem_univ q))) h).trans
        (stalk_fraction_tower q (f a))))

/-- The norm of rational functions on the affine schemes is exactly the usual
algebraic norm. The field embedding is not an extra hypothesis. -/
theorem affine_schemeFieldNorm {A B : CommRingCat.{u}} [IsDomain A] [IsDomain B]
    [Algebra A B] [FaithfulSMul A B] (f : A ⟶ B) (h : f.hom = algebraMap A B)
    [IsDominant (Spec.map f)] (z : FractionRing B) :
    schemeFieldNorm (Spec.map f) (affineRatFunction B z) =
      affineRatFunction A (Algebra.norm (FractionRing A) z) := by
  let G := functionFieldMapOfGeneric (Spec.map f) (map_generic_of_dominant _)
  let : Algebra (Spec A).functionField (Spec B).functionField := G.hom.toAlgebra
  let e := (FractionRing.algEquiv A (Spec A).functionField).toRingEquiv
  let d := (FractionRing.algEquiv B (Spec B).functionField).toRingEquiv
  have hc : (algebraMap (Spec A).functionField (Spec B).functionField).comp e.toRingHom =
      d.toRingHom.comp (algebraMap (FractionRing A) (FractionRing B)) := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro a
    change G ((FractionRing.algEquiv A _) (algebraMap A (FractionRing A) a)) =
      (FractionRing.algEquiv B _) (algebraMap (FractionRing A) (FractionRing B) (algebraMap A _ a))
    rw [AlgEquiv.commutes,← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply A B (FractionRing B),
      AlgEquiv.commutes,← h]
    exact affine_pull_constants f a
  exact (e.eq_symm_apply.mp (Algebra.norm_eq_of_equiv_equiv e d hc z)).symm

/-- Residue degrees compose; this also applies when one of the two morphisms
is an open immersion of degree one. -/
theorem scheme_residueDegree_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).residueDegree x = g.residueDegree (f x) * f.residueDegree x := by
  let : Algebra (Z.residueField (g (f x))) (Y.residueField (f x)) := (g.residueFieldMap (f x)).hom.toAlgebra
  let : Algebra (Y.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  let : Algebra (Z.residueField (g (f x))) (X.residueField x) := ((f ≫ g).residueFieldMap x).hom.toAlgebra
  let : IsScalarTower (Z.residueField (g (f x))) (Y.residueField (f x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp f g x))
  exact (Module.finrank_mul_finrank (Z.residueField (g (f x))) (Y.residueField (f x)) (X.residueField x)).symm

/-- The points in a fibre are unaltered by restricting source and target to
the pullback of an open chart. -/
def chartFiberEquiv {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (i : X' ⟶ X) (j : Y' ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : f' ≫ j = i ≫ f) (hr : Set.range i = f ⁻¹' Set.range j) (y : Y') :
    (f' ⁻¹' {y}) ≃ (f ⁻¹' {j y}) := by
  have hc (x : X') : j (f' x) = f (i x) := congrArg (fun g : X' ⟶ Y ↦ g x) h
  let e (x : f' ⁻¹' {y}) : f ⁻¹' {j y} :=
    ⟨i x.1,(hc x.1).symm.trans (congrArg j (show f' x.1 = y from x.prop))⟩
  apply Equiv.ofBijective e
  constructor
  · intro x x' hx
    exact Subtype.ext (i.isOpenEmbedding.injective (congrArg Subtype.val hx))
  · intro x
    have hi : x.1 ∈ Set.range i := by
      rw [hr]
      exact ⟨y,(show f x.1 = j y from x.prop).symm⟩
    obtain ⟨x',hx'⟩ := hi
    have hx : f' x' = y := j.isOpenEmbedding.injective <|
      (hc x').trans ((congrArg f hx').trans (show f x.1 = j y from x.prop))
    exact ⟨⟨x',hx⟩,Subtype.ext hx'⟩

@[simp] theorem chartFiberEquiv_apply {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (i : X' ⟶ X) (j : Y' ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : f' ≫ j = i ≫ f) (hr : Set.range i = f ⁻¹' Set.range j) (y : Y')
    (x : f' ⁻¹' {y}) : (chartFiberEquiv f f' i j h hr y x).1 = i x.1 := rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

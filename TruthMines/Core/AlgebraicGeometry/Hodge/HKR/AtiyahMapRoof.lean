module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahConnectingCocycle
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! # Exact functors applied to one roof, without preserving projectives
This applies in particular to sheafification of the affine tensor envelope;
its image of the fixed projective resolution need not be projective.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits HomologicalComplex DerivedCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
universe u v w t
variable {C : Type u} [Category.{v} C] [CategoryTheory.Abelian C]
  {D : Type w} [Category.{t} D] [CategoryTheory.Abelian D] [HasExt C] [HasExt D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CochainComplex CochainComplex.HomComplex in
/-- At the underlying single-term cocycle an additive functor introduces
no new sign. This also specifies the actual cochain representative in the
target category. -/
theorem mapSingleRepresentative {P : CochainComplex C ℤ} {M : C}
    {p q n p' : ℤ} (h : p+n=q) (hp : p'+1=p) (v : P.X p ⟶ M)
    (hv : P.d p' p ≫ v = 0) :
    ∃ hv', ShiftedHom.map (Cocycle.equivHomShift.symm (Cocycle.toSingleMk v h p' hp hv))
          (F.mapHomologicalComplex (.up ℤ)) ≫ ((F.mapCochainComplexSingleFunctor q).hom.app M)⟦n⟧' =
      Cocycle.equivHomShift.symm (Cocycle.toSingleMk
        (K := (F.mapHomologicalComplex (.up ℤ)).obj P) (F.map v) h p' hp hv') := by
  have hv' : F.map (P.d p' p) ≫ F.map v = 0 := by rw [← F.map_comp, hv, F.map_zero]
  refine ⟨hv', ?_⟩
  subst q
  ext l
  by_cases hl : l = p
  · subst l
    simp only [ShiftedHom.map, HomologicalComplex.comp_f, CochainComplex.shiftFunctor_map_f',
      Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
      Category.comp_id, shiftedCocycle_f, Cocycle.toSingleMk_coe, Cochain.toSingleMk_v,
      Functor.mapCochainComplexSingleFunctor, singleMapHomologicalComplex_hom_app_self,
      Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, F.map_id, Category.id_comp]
    let e := singleObjXSelf (.up ℤ) (p+n) M
    change F.map v ≫ F.map e.inv ≫ 𝟙 (F.obj _) ≫ F.map e.hom ≫
      (singleObjXSelf (.up ℤ) (p+n) (F.obj M)).inv = _
    rw [Category.id_comp, Iso.inv_hom_id_map_assoc]
  · exact (isZero_single_obj_X (.up ℤ) (p+n) (F.obj M) (l+n) (by omega)).eq_of_tgt _ _

/-- Applying an exact functor to a roof is computed by applying it to the
two explicit complex maps and the single-degree target. No projectivity
or injectivity is required in the output category. -/
theorem exactFunctorExtRoof {X Y : C} {n : ℕ} {P : CochainComplex C ℤ}
    (π : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (v : ShiftedHom P ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ))
    (x : Ext X Y n) (h : Q.map π ≫ x.hom = v.map Q) :
    Q.map (((F.mapHomologicalComplex (.up ℤ)).map π) ≫ (F.mapCochainComplexSingleFunctor 0).hom.app X) ≫
        (x.mapExactFunctor F).hom =
      (v.map (F.mapHomologicalComplex (.up ℤ))).map Q ≫
        (Q.map ((F.mapCochainComplexSingleFunctor 0).hom.app Y))⟦(n : ℤ)⟧' := by
  let A := F.mapDerivedCategory
  let L := F.mapHomologicalComplex (.up ℤ)
  let e := F.mapDerivedCategoryFactors
  let j := F.mapDerivedCategorySingleFunctor 0
  let i := F.mapCochainComplexSingleFunctor 0
  let SX := (CochainComplex.singleFunctor C 0).obj X
  let SY := (CochainComplex.singleFunctor C 0).obj Y
  have hX : Q.map (i.hom.app X) ≫ j.inv.app X = e.inv.app SX := by
    rw [← F.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app]
    simp only [j, Category.assoc, Iso.hom_inv_id_app]
    exact Category.comp_id _
  have hY : j.hom.app Y = e.hom.app SY ≫ Q.map (i.hom.app Y) := by
    rw [← F.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app]
    simp only [j, Category.assoc, Iso.hom_inv_id_app_assoc, e, SY]
  have hπ : Q.map (L.map π) ≫ e.inv.app SX = e.inv.app P ≫ A.map (Q.map π) := e.inv.naturality π
  have hx : A.map (Q.map π) ≫ x.hom.map A = (v.map Q).map A := by
    change A.map (Q.map π) ≫ A.map x.hom ≫ _ = A.map (v.map Q) ≫ _
    rw [← A.map_comp_assoc, h]
    rfl
  have hn := ShiftedHom.map_naturality_1 v e
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.comp_map] at hn
  rw [Ext.mapExactFunctor_hom, Q.map_comp, Category.assoc]
  change Q.map (L.map π) ≫ Q.map (i.hom.app X) ≫ j.inv.app X ≫ x.hom.map A ≫ _ = _
  rw [← Category.assoc (Q.map (i.hom.app X)), hX, ← Category.assoc, hπ, Category.assoc,
    ← Category.assoc (A.map (Q.map π)), hx, hY, (shiftFunctor _ (n : ℤ)).map_comp]
  simpa only [Category.assoc] using congrArg (fun m => m ≫ (Q.map (i.hom.app Y))⟦(n : ℤ)⟧') hn

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah

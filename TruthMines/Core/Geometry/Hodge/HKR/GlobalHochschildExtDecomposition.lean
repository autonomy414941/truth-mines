module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TruthMines.Core.Geometry.Hodge.HKR.GeometricDiagonalExteriorSummands

/-! # The exterior-Ext form of the global cohomological HKR decomposition

Negative Ext is zero, rather than Ext in degree zero. All sheaf coefficients
are allowed, including modules which are not quasi-coherent.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry DerivedCategory Limits

namespace TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR
universe u v w

attribute [local instance] HasDerivedCategory.standard

/-- Ordinary Ext in a signed degree, zero below degree zero. -/
def signedExt {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    (A B : C) (n : ℤ) : AddCommGrpCat.{w} :=
  if 0 ≤ n then AddCommGrpCat.of (Abelian.Ext.{w} A B n.toNat) else AddCommGrpCat.of PUnit

/-- The ordinary postcomposition action in signed degree; in negative
degree both groups are the actual zero group. -/
def signedExtMap {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    (A : C) {B D : C} (k : B ⟶ D) (n : ℤ) :
    signedExt.{u,v,w} A B n ⟶ signedExt.{u,v,w} A D n := by
  unfold signedExt
  by_cases h : 0 ≤ n
  · rw [ite_eq_left h, ite_eq_left h]
    exact (Abelian.extFunctorObj.{w} A n.toNat).map k
  · rw [ite_eq_right h, ite_eq_right h]
    exact 0

private def exteriorShiftToExt {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    (A B : C) (i q : ℕ) :
    ShiftedHom ((singleFunctor C (-(q : ℤ))).obj A) ((singleFunctor C 0).obj B) (i : ℤ) ≃+
      signedExt.{u,v,w} A B ((i : ℤ) - (q : ℤ)) := by
  let D := DerivedCategory C
  let S₀ := singleFunctor C 0
  let S := singleFunctor C (-(q : ℤ))
  let F := shiftFunctor D (-(q : ℤ))
  let n := (i : ℤ) - (q : ℤ)
  by_cases h : 0 ≤ n
  · unfold signedExt
    rw [ite_eq_left h]
    let j := n.toNat
    have hj : (j : ℤ) = n := Int.toNat_of_nonneg h
    let a : F.obj (S.obj A) ≅ S₀.obj A :=
      ((singleFunctors C).shiftIso (-(q : ℤ)) 0 (-(q : ℤ)) (by omega)).app A
    let b : F.obj ((S₀.obj B)⟦(i : ℤ)⟧) ≅ (S₀.obj B)⟦(j : ℤ)⟧ :=
      (shiftFunctorAdd' D (i : ℤ) (-(q : ℤ)) (j : ℤ) (by dsimp [n] at hj; omega)).symm.app _
    exact (AddEquiv.ofBijective F.mapAddHom ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective _ _)).trans <|
      (Linear.homCongr ℤ a b).toAddEquiv.trans Abelian.Ext.homAddEquiv.symm
  · unfold signedExt
    rw [ite_eq_right h]
    let e : (S₀.obj B)⟦(i : ℤ)⟧ ≅ (singleFunctor C (-(i : ℤ))).obj B :=
      ((singleFunctors C).shiftIso (i : ℤ) (-(i : ℤ)) 0 (by omega)).app B
    have : Subsingleton (S.obj A ⟶ (singleFunctor C (-(i : ℤ))).obj B) :=
      subsingleton_of_forall_eq 0 (fun z => DerivedCategory.TStructure.t.zero_of_isLE_of_isGE z
        (-(q : ℤ)) (-(i : ℤ)) (by dsimp [n] at h; omega) inferInstance inferInstance)
    letI : Unique (S.obj A ⟶ (singleFunctor C (-(i : ℤ))).obj B) := uniqueOfSubsingleton 0
    exact (Linear.homCongr ℤ (Iso.refl (S.obj A)) e).toAddEquiv.trans AddEquiv.ofUnique

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem exteriorShiftToExt_postcomp {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    (A : C) {B D : C} (k : B ⟶ D) (i q : ℕ)
    (x : ShiftedHom ((singleFunctor C (-(q : ℤ))).obj A) ((singleFunctor C 0).obj B) (i : ℤ)) :
    exteriorShiftToExt.{u,v,w} A D i q (x ≫ ((singleFunctor C 0).map k)⟦(i : ℤ)⟧') =
      signedExtMap.{u,v,w} A k ((i : ℤ) - (q : ℤ)) (exteriorShiftToExt A B i q x) := by
  let n := (i : ℤ) - (q : ℤ)
  let F := shiftFunctor (DerivedCategory C) (-(q : ℤ))
  let S := singleFunctor C 0
  by_cases h : 0 ≤ n
  · let j := n.toNat
    have hj : (j : ℤ) = n := Int.toNat_of_nonneg h
    let a := ((singleFunctors C).shiftIso (-(q : ℤ)) 0 (-(q : ℤ)) (by omega)).app A
    let b := (shiftFunctorAdd' (DerivedCategory C) (i : ℤ) (-(q : ℤ)) (j : ℤ)
      (by dsimp [n] at hj; omega)).symm
    have hb := b.hom.naturality (S.map k)
    have hs := (Abelian.Ext.hom_comp_singleFunctor_map_shift
      (Abelian.Ext.homAddEquiv.symm ((a.inv ≫ F.map x) ≫ b.hom.app _)) k).symm
    unfold exteriorShiftToExt signedExtMap
    simp only [dif_pos h]
    apply Abelian.Ext.homAddEquiv.injective
    change (a.inv ≫ F.map (x ≫ _)) ≫ b.hom.app _ = _
    rw [hs, Functor.map_comp]
    simp only [Category.assoc, ← Category.assoc (F.map x), hb]
  · have z : Subsingleton (signedExt.{u,v,w} A D ((i : ℤ) - (q : ℤ))) := by
      unfold signedExt
      rw [ite_eq_right h]
      infer_instance
    exact z.elim _ _

variable {X S : Scheme.{u}} (f : X ⟶ S) [Fact (IsField (baseGlobalSections S))]
  [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f] [IsSeparated f]

/-- On a quasi-compact smooth separated scheme over a field of characteristic
zero, and for every module sheaf, Hochschild Ext on the actual fiber square
splits as the sum of the usual Ext groups of the exterior differential forms.
No caller supplies a projective resolution, a degeneration or a degree bound. -/
@[no_expose] def geometricDiagonalExtDecomposition [CompactSpace X]
    (M : X.Modules) (i : ℕ) :
    diagonalHochschildExt f M i ≃+ (∀ q : Fin (exteriorBound f + 1),
      signedExt.{_,_,u} (ordinaryForms f q.val) M ((i : ℤ) - (q.val : ℤ))) :=
  (geometricDiagonalExtBoundedSummands f (Γ(S, ⊤)) S.isoSpec.symm M i).trans
    (AddEquiv.piCongrRight (fun q => exteriorShiftToExt (ordinaryForms f q.val) M i q.val))

/-- The native geometric diagonal action agrees componentwise with the
ordinary Yoneda postcomposition on the global exterior-Ext decomposition. -/
theorem geometricDiagonalExtDecomposition_postcomp [CompactSpace X] {M N : X.Modules}
    (k : M ⟶ N) (i : ℕ) (x : diagonalHochschildExt f M i) (q : Fin (exteriorBound f + 1)) :
    geometricDiagonalExtDecomposition f N i
      (x.comp (Abelian.Ext.mk₀ ((diagonalPushforward f).map k)) (add_zero i)) q =
    signedExtMap.{_,_,u} (ordinaryForms f q.val) k ((i : ℤ) - (q.val : ℤ))
      (geometricDiagonalExtDecomposition f M i x q) := by
  change exteriorShiftToExt _ _ _ _
    (geometricDiagonalExtExteriorSummands f _ _ _ _ _ _ _ q) = _
  rw [geometricDiagonalExtExteriorSummands_postcomp, exteriorShiftToExt_postcomp]
  rfl

end TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

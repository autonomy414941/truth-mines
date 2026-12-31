module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricDiagonalExteriorSummands

/-! # The exterior-Ext form of the global cohomological HKR decomposition

Negative Ext is zero, rather than Ext in degree zero. All sheaf coefficients
are allowed, including modules which are not quasi-coherent.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry DerivedCategory Limits

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR
universe u v w

attribute [local instance] HasDerivedCategory.standard

/-- Ordinary Ext in a signed degree, zero below degree zero. -/
def signedExt {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    (A B : C) (n : ℤ) : AddCommGrpCat.{w} :=
  match n with
  | .ofNat j => AddCommGrpCat.of (Abelian.Ext.{w} A B j)
  | .negSucc _ => AddCommGrpCat.of PUnit

/-- The ordinary postcomposition action in signed degree; in negative
degree both groups are the actual zero group. -/
def signedExtMap {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    (A : C) {B D : C} (k : B ⟶ D) (n : ℤ) :
    signedExt.{u,v,w} A B n ⟶ signedExt.{u,v,w} A D n :=
  match n with
  | .ofNat j => (Abelian.extFunctorObj.{w} A j).map k
  | .negSucc _ => 0

private def exteriorShiftToExt {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    (A B : C) (i q : ℕ) (n : ℤ) (hn : (i : ℤ) - (q : ℤ) = n) :
    ShiftedHom ((singleFunctor C (-(q : ℤ))).obj A) ((singleFunctor C 0).obj B) (i : ℤ) ≃+
      signedExt.{u,v,w} A B n := by
  let D := DerivedCategory C
  let S₀ := singleFunctor C 0
  let S := singleFunctor C (-(q : ℤ))
  let F := shiftFunctor D (-(q : ℤ))
  cases n with
  | ofNat j =>
    let a : F.obj (S.obj A) ≅ S₀.obj A :=
      ((singleFunctors C).shiftIso (-(q : ℤ)) 0 (-(q : ℤ)) (by omega)).app A
    let b : F.obj ((S₀.obj B)⟦(i : ℤ)⟧) ≅ (S₀.obj B)⟦(j : ℤ)⟧ :=
      (shiftFunctorAdd' D (i : ℤ) (-(q : ℤ)) (j : ℤ)
        (by simpa only [sub_eq_add_neg, Int.ofNat_eq_natCast] using hn)).symm.app _
    exact (AddEquiv.ofBijective F.mapAddHom ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective _ _)).trans <|
      (Linear.homCongr ℤ a b).toAddEquiv.trans Abelian.Ext.homAddEquiv.symm
  | negSucc j =>
    let e : (S₀.obj B)⟦(i : ℤ)⟧ ≅ (singleFunctor C (-(i : ℤ))).obj B :=
      ((singleFunctors C).shiftIso (i : ℤ) (-(i : ℤ)) 0 (by omega)).app B
    have : Subsingleton (S.obj A ⟶ (singleFunctor C (-(i : ℤ))).obj B) :=
      subsingleton_of_forall_eq 0 (fun z => DerivedCategory.TStructure.t.zero_of_isLE_of_isGE z
        (-(q : ℤ)) (-(i : ℤ)) (by omega) inferInstance inferInstance)
    letI : Unique (S.obj A ⟶ (singleFunctor C (-(i : ℤ))).obj B) := uniqueOfSubsingleton 0
    exact (Linear.homCongr ℤ (Iso.refl (S.obj A)) e).toAddEquiv.trans
      (AddEquiv.ofUnique (M := _) (N := PUnit))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem exteriorShiftToExt_postcomp {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    (A : C) {B D : C} (k : B ⟶ D) (i q : ℕ) (n : ℤ) (hn : (i : ℤ) - (q : ℤ) = n)
    (x : ShiftedHom ((singleFunctor C (-(q : ℤ))).obj A) ((singleFunctor C 0).obj B) (i : ℤ)) :
    exteriorShiftToExt.{u,v,w} A D i q n hn (x ≫ ((singleFunctor C 0).map k)⟦(i : ℤ)⟧') =
      signedExtMap.{u,v,w} A k n (exteriorShiftToExt A B i q n hn x) := by
  let F := shiftFunctor (DerivedCategory C) (-(q : ℤ))
  let S := singleFunctor C 0
  cases n with
  | ofNat j =>
    let a := ((singleFunctors C).shiftIso (-(q : ℤ)) 0 (-(q : ℤ)) (by omega)).app A
    let b := (shiftFunctorAdd' (DerivedCategory C) (i : ℤ) (-(q : ℤ)) (j : ℤ)
      (by simpa only [sub_eq_add_neg, Int.ofNat_eq_natCast] using hn)).symm
    have hb := b.hom.naturality (S.map k)
    apply (Abelian.Ext.homAddEquiv (X := A) (Y := D) (n := j)).injective
    change (Abelian.Ext.homAddEquiv.symm ((a.inv ≫ F.map (x ≫ _)) ≫ b.hom.app _)).hom =
      ((Abelian.Ext.homAddEquiv.symm ((a.inv ≫ F.map x) ≫ b.hom.app _)).comp
        (Abelian.Ext.mk₀ k) (add_zero j)).hom
    rw [← Abelian.Ext.hom_comp_singleFunctor_map_shift]
    change Abelian.Ext.homAddEquiv (Abelian.Ext.homAddEquiv.symm _) =
      Abelian.Ext.homAddEquiv (Abelian.Ext.homAddEquiv.symm _) ≫ _
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, F.map_comp]
    simp only [Category.assoc]
    exact congrArg (fun t => a.inv ≫ F.map x ≫ t) hb
  | negSucc j => exact @Subsingleton.elim PUnit inferInstance _ _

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
    (AddEquiv.piCongrRight (fun q => exteriorShiftToExt (ordinaryForms f q.val) M i q.val _ rfl))

/-- The native geometric diagonal action agrees componentwise with the
ordinary Yoneda postcomposition on the global exterior-Ext decomposition. -/
theorem geometricDiagonalExtDecomposition_postcomp [CompactSpace X] {M N : X.Modules}
    (k : M ⟶ N) (i : ℕ) (x : diagonalHochschildExt f M i) (q : Fin (exteriorBound f + 1)) :
    geometricDiagonalExtDecomposition f N i
      (x.comp (Abelian.Ext.mk₀ ((diagonalPushforward f).map k)) (add_zero i)) q =
    signedExtMap.{_,_,u} (ordinaryForms f q.val) k ((i : ℤ) - (q.val : ℤ))
      (geometricDiagonalExtDecomposition f M i x q) := by
  simp only [geometricDiagonalExtDecomposition, AddEquiv.trans_apply, AddEquiv.piCongrRight_apply]
  rw [geometricDiagonalExtBoundedSummands_postcomp, exteriorShiftToExt_postcomp]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

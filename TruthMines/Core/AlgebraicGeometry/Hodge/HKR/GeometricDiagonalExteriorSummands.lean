module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricDiagonalDerivedHKR

/-! # The global finite exterior summands for arbitrary coefficients

The splitting happens before taking Hom; the summands are actual derived
maps from the geometric exterior powers positioned in degrees `-q`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex DerivedCategory

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR
universe u

attribute [local instance] HasDerivedCategory.standard

private def homFromFiniteSum {C : Type*} [Category* C] [Preadditive C]
    {J : Type*} [Fintype J] (A : J → C) [HasBiproduct A] (T : C) :
    (biproduct A ⟶ T) ≃+ (∀ j, A j ⟶ T) where
  toFun a j := biproduct.ι A j ≫ a
  invFun a := biproduct.desc a
  left_inv _ := by ext; simp
  right_inv _ := by funext; simp
  map_add' _ _ := by funext; simp

private theorem homFromFiniteSum_apply {C : Type*} [Category* C] [Preadditive C]
    {J : Type*} [Fintype J] (A : J → C) [HasBiproduct A] (T : C)
    (x : biproduct A ⟶ T) (j : J) :
    homFromFiniteSum A T x j = biproduct.ι A j ≫ x := rfl

private theorem homCongrRefl_apply {C : Type*} [Category* C] [Preadditive C]
    {A B T : C} (e : A ≅ B) (x : A ⟶ T) :
    (Linear.homCongr ℤ e (Iso.refl T)).toAddEquiv x = e.inv ≫ x := by
  change (e.inv ≫ x) ≫ 𝟙 _ = _
  exact Category.comp_id _

variable {X S : Scheme.{u}} (f : X ⟶ S) [Fact (IsField (baseGlobalSections S))]
  [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f] [IsSeparated f]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The separated smooth geometric diagonal Ext is the finite product of
the derived maps out of the individual geometric exterior powers. All
coefficient modules and all degrees are allowed. -/
@[no_expose] def geometricDiagonalExtExteriorSummands (R : CommRingCat.{u}) (eS : Spec R ≅ S)
    (M : X.Modules) (i d : ℕ) (hd : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p)) :
    diagonalHochschildExt f M i ≃+ (∀ p : Fin (d + 1),
      ShiftedHom ((DerivedCategory.singleFunctor X.Modules (-(p.val : ℤ))).obj (ordinaryForms f p.val))
        ((DerivedCategory.singleFunctor X.Modules 0).obj M) (i : ℤ)) := by
  let H := DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.ι (C := X.Modules)
  have : H.Additive := by dsimp [H]; infer_instance
  let A := fun p : Fin (d + 1) =>
    (DerivedCategory.singleFunctor X.Modules (-(p.val : ℤ))).obj (ordinaryForms f p.val)
  let D := ordinaryExteriorPlus f d hd
  let b := mapOrdinaryExteriorSplit f H d hd
  let s (p : Fin (d + 1)) := singlePlus (ordinaryForms f p.val) (-(p.val : ℤ))
  let e (p : Fin (d + 1)) : H.obj (s p) ≅ A p :=
    (DerivedCategory.Plus.QCompιIso X.Modules).app (s p) ≪≫
      (singleFunctorIsoCompQ X.Modules (-(p.val : ℤ))).symm.app (ordinaryForms f p.val)
  let t : Q.obj (ordinaryExteriorCochain f) ≅ biproduct A :=
    ((DerivedCategory.Plus.QCompιIso X.Modules).app D).symm ≪≫ b ≪≫ biproduct.mapIso e
  exact (geometricDiagonalExtToDerivedExterior f R eS M i).trans <|
    (Linear.homCongr ℤ t (Iso.refl _)).toAddEquiv.trans (homFromFiniteSum A _)

/-- Every component of the split comparison commutes with postcomposition
by a genuine coefficient map. The finite biproduct is independent of M. -/
theorem geometricDiagonalExtExteriorSummands_postcomp (R : CommRingCat.{u}) (eS : Spec R ≅ S)
    {M N : X.Modules} (k : M ⟶ N) (i d : ℕ) (hd : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p))
    (x : diagonalHochschildExt f M i) (q : Fin (d + 1)) :
    geometricDiagonalExtExteriorSummands f R eS N i d hd
      (x.comp (Abelian.Ext.mk₀ ((diagonalPushforward f).map k)) (add_zero i)) q =
      geometricDiagonalExtExteriorSummands f R eS M i d hd x q ≫
        ((DerivedCategory.singleFunctor X.Modules 0).map k)⟦(i : ℤ)⟧' := by
  simp only [geometricDiagonalExtExteriorSummands, AddEquiv.trans_apply,
    geometricDiagonalExtToDerivedExterior_postcomp, homFromFiniteSum_apply,
    homCongrRefl_apply, Category.assoc]

/-- Quasi-compactness supplies its own finite range; the exterior cutoff
does not require a user-supplied bound. -/
@[no_expose] def geometricDiagonalExtBoundedSummands [CompactSpace X]
    (R : CommRingCat.{u}) (eS : Spec R ≅ S) (M : X.Modules) (i : ℕ) :=
  geometricDiagonalExtExteriorSummands f R eS M i (exteriorBound f) (exteriorBound_spec f)

/-- The same coefficient square holds for the canonical quasi-compact cutoff. -/
theorem geometricDiagonalExtBoundedSummands_postcomp [CompactSpace X]
    (R : CommRingCat.{u}) (eS : Spec R ≅ S) {M N : X.Modules} (k : M ⟶ N) (i : ℕ)
    (x : diagonalHochschildExt f M i) (q : Fin (exteriorBound f + 1)) :
    geometricDiagonalExtBoundedSummands f R eS N i
      (x.comp (Abelian.Ext.mk₀ ((diagonalPushforward f).map k)) (add_zero i)) q =
      geometricDiagonalExtBoundedSummands f R eS M i x q ≫
        ((DerivedCategory.singleFunctor X.Modules 0).map k)⟦(i : ℤ)⟧' :=
  geometricDiagonalExtExteriorSummands_postcomp f R eS k i _ _ x q

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

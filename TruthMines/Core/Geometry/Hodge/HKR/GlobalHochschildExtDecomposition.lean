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

end TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

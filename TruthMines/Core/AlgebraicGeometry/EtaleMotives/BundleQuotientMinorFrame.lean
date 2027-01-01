/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BundleQuotientMinor
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # The complementary frame on a unit-minor open
A maximal minor invertible on an open gives an isomorphism from the
selected summand onto the quotient sheaf. Ordinary row elimination
identifies the actual kernel with the complementary summand. -/

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open TruthMines.Core.NumberTheory.Transcendence
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {X : Scheme.{u}} {E F : X.Modules} {m n : ℕ} {U : X.Opens}
  (q : E ⟶ F) (e : OpenVectorFrame E U m) (c : OpenVectorFrame F U n)
  (T : Set.powersetCard (Fin m) n)

abbrev chosenColumns :=
  biproduct.desc (fun i : Fin n ↦ biproduct.ι _ (enumSub T i) ≫ e.hom)

abbrev minorEnd : F.over U ⟶ F.over U :=
  c.inv ≫ chosenColumns e T ≫ q.over U

theorem minorEnd_column {W : X.Opens} (h : W ≤ U) (i : Fin n) :
    (minorEnd q e c T).val.app (op (Over.mk (homOfLE h))) (sectionBasis c h i) =
      q.app W (sectionBasis e h (enumSub T i)) := by
  have eq : (biproduct.ι _ i ≫ c.hom) ≫ minorEnd q e c T =
        (biproduct.ι _ (enumSub T i) ≫ e.hom) ≫ q.over U := by simp [minorEnd,chosenColumns]
  have H := congrArg (fun t ↦ t.val.app (op (Over.mk (homOfLE h))) (1 : Γ(X,W))) eq
  rw [← column_at_one c h i,← column_at_one e h (enumSub T i)]
  exact H

theorem minorEnd_matrix {W : X.Opens} (h : W ≤ U) :
    LinearMap.toMatrix (sectionBasis c h) (sectionBasis c h)
      (show Γ(F,W) →ₗ[Γ(X,W)] Γ(F,W) from ((minorEnd q e c T).val.app (op (Over.mk (homOfLE h)))).hom) =
      (frameMatrix q e c h).submatrix id (enumSub T) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (sectionBasis c h).repr ((minorEnd q e c T).val.app (op (Over.mk (homOfLE h))) (sectionBasis c h j)) i = _
  rw [minorEnd_column q e c T h j,Matrix.submatrix_apply,frameMatrix,LinearMap.toMatrix_apply]
  rfl

theorem isIso_minorEnd
    (hu : ∀ (W : X.Opens) (h : W ≤ U), IsUnit ((frameMatrix q e c h).submatrix id (enumSub T)).det) :
    IsIso (minorEnd q e c T) := by
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf (X.ringCatSheaf.over U))]
  rw [← ObjectProperty.isIso_hom_iff,NatTrans.isIso_iff_isIso_app]
  intro B
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let W := B.unop.left
  let h : W ≤ U := B.unop.hom.le
  let b := sectionBasis c h
  let l : Γ(F,W) →ₗ[Γ(X,W)] Γ(F,W) := ((minorEnd q e c T).val.app B).hom
  let A := (frameMatrix q e c h).submatrix id (enumSub T)
  have hl : Matrix.toLin b b A = l := by
    rw [← show LinearMap.toMatrix b b l = A from minorEnd_matrix q e c T h,Matrix.toLin_toMatrix]
  change Function.Bijective l
  rw [← hl]
  exact (A.toLinearEquiv b (hu W h)).bijective

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient

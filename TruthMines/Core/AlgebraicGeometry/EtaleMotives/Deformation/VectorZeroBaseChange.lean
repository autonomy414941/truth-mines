/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorAffineZeroSection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpaceBaseChange
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Arbitrary base change of the geometric zero section
The symmetric-algebra augmentation commutes with the actual semilinear
restriction of linear generators. Hence the zero section, including its
scheme-theoretic kernel ideal, is Cartesian even for a nonflat base map. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SymmetricAlgebra
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ZeroSection
open Projectivization
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules) (d : ℕ) (h : HasLocalFrames E d)
local notation "F" => VectorTotalSpace.ChangeBase.pulledModule (f:=f) (E:=E)
local notation "hF" => HasLocalFrames.pullback f h
open Projectivization.ChangeBase
private abbrev aug (A M : Type u) [CommRing A] [AddCommGroup M] [Module A M] :
    SymmetricAlgebra A M →+* A := SymmetricAlgebra.algebraMapInv.toRingHom

private theorem pair_aug (A : Pair f E d) :
    (aug Γ(X,A.source.val) Γ(F,A.source.val)).comp A.graded.toRingHom =
      A.scalar.comp (aug Γ(Y,A.target.val.val) Γ(E,A.target.val.val)) := by
  apply RingHom.ext
  intro x
  induction x using SymmetricAlgebra.induction with
  | algebraMap r =>
    change SymmetricAlgebra.algebraMapInv (A.graded (algebraMap _ _ r)) = A.scalar (SymmetricAlgebra.algebraMapInv (algebraMap _ _ r))
    rw [Pair.graded_scalar,AlgHom.commutes,AlgHom.commutes]
    rfl
  | ι m =>
    change SymmetricAlgebra.algebraMapInv (A.graded (ι _ _ m)) = A.scalar (SymmetricAlgebra.algebraMapInv (ι _ _ m))
    simp only [Pair.graded_generator,SymmetricAlgebra.algebraMapInv_ι,map_zero]
  | mul a b ha hb => simpa only [map_mul] using congrArg₂ (· * ·) ha hb
  | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb

theorem zero_natural :
    VectorTotalSpace.affineZero (F) d (hF) ≫ VectorTotalSpace.ChangeBase.baseChangeMap (f:=f) h =
      f ≫ VectorTotalSpace.affineZero E d h := by
  apply (pairCover f E d h).hom_ext
  intro A
  apply (cancel_epi A.source.property.isoSpec.inv).mp
  have eq := IsAffineOpen.SpecMap_appLE_fromSpec f A.target.val.property A.source.property A.property
  change A.source.property.isoSpec.inv ≫ A.source.val.ι ≫ _ = A.source.property.isoSpec.inv ≫ A.source.val.ι ≫ _
  rw [←Category.assoc,←Category.assoc,←Category.assoc,
    VectorTotalSpace.affineZero_on_chart (F) d (hF) A.framed,Category.assoc,VectorTotalSpace.ChangeBase.onChart]
  have er : (A.source.property.isoSpec.inv ≫ A.source.val.ι) ≫ f =
      Spec.map (f.appLE _ _ A.property) ≫ (A.target.val.property.isoSpec.inv ≫ A.target.val.val.ι) := eq.symm
  rw [←Category.assoc _ f,er,Category.assoc,VectorTotalSpace.affineZero_on_chart]
  rw [←Category.assoc,←Category.assoc]
  apply congrArg (· ≫ VectorTotalSpace.affineIn E d h A.target)
  rw [←Spec.map_comp,←Spec.map_comp]
  exact congrArg (fun q ↦ Spec.map (CommRingCat.ofHom q)) (pair_aug f E d A)

theorem zero_square :
    IsPullback (VectorTotalSpace.affineZero (F) d (hF)) f
      (VectorTotalSpace.ChangeBase.baseChangeMap (f:=f) h) (VectorTotalSpace.affineZero E d h) := by
  apply IsPullback.of_right (t := (VectorTotalSpace.ChangeBase.isPullback (f:=f) h).flip)
    _ (zero_natural f E d h)
  simp only [VectorTotalSpace.affineZero_over]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

theorem zeroIdeal_baseChange :
    (VectorTotalSpace.affineZero E d h).ker.comap (VectorTotalSpace.ChangeBase.baseChangeMap (f:=f) h) =
      (VectorTotalSpace.affineZero (F) d (hF)).ker := by
  let S := zero_square f E d h
  rw [←Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,←S.isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ZeroSection
end

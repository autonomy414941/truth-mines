/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SemilocalDivisorLength
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.RamificationInertia.Inertia

/-! # Residue degrees on a morphism of affine schemes

The coefficient occurring in the native pushforward of algebraic cycles
is the inertia degree of the actual prime over its contraction. In the
finite local case this is exactly the branch degree of the norm formula.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

universe u
set_option backward.isDefEq.respectTransparency false

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

private theorem residue_square (q : PrimeSpectrum B) :
    let f := CommRingCat.ofHom (algebraMap A B)
    let p := q.comap (algebraMap A B)
    CommRingCat.ofHom (algebraMap A p.asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso (CommRingCat.of A) p).inv ≫ (Spec.map f).residueFieldMap q =
        f ≫ CommRingCat.ofHom (algebraMap B q.asIdeal.ResidueField) ≫
          (Scheme.Spec.residueFieldIso (CommRingCat.of B) q).inv := by
  dsimp only
  rw [Scheme.Spec.algebraMap_residueFieldIso_inv_assoc (CommRingCat.of A) (q.comap (algebraMap A B)),
    Scheme.Spec.algebraMap_residueFieldIso_inv (CommRingCat.of B) q]
  let f : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A B)
  rw [Scheme.ΓSpecIso_inv_naturality_assoc f]
  have h := congrArg ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ ·) (Scheme.Γevaluation_naturality (Spec.map f) q)
  simpa only [f,Scheme.Γevaluation,Scheme.evaluation,Category.assoc,Spec.map_apply,
    CommRingCat.hom_ofHom] using! h

/-- The native residue extension degree of the scheme morphism, without
normality, maximality, separability, or finiteness hypotheses. -/
theorem spec_residueDegree_eq_inertiaDeg (q : PrimeSpectrum B) :
    (Spec.map (CommRingCat.ofHom (algebraMap A B))).residueDegree q = q.asIdeal.inertiaDeg A := by
  let f := CommRingCat.ofHom (algebraMap A B)
  let p := q.comap (algebraMap A B)
  let := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
  let : Algebra ((Spec (CommRingCat.of A)).residueField p) ((Spec (CommRingCat.of B)).residueField q) :=
    ((Spec.map f).residueFieldMap q).hom.toAlgebra
  symm
  rw [Ideal.inertiaDeg_eq p.asIdeal q.asIdeal]
  change Module.finrank p.asIdeal.ResidueField q.asIdeal.ResidueField =
    Module.finrank ((Spec (CommRingCat.of A)).residueField p) ((Spec (CommRingCat.of B)).residueField q)
  apply Algebra.finrank_eq_of_equiv_equiv (Scheme.Spec.residueFieldIso (CommRingCat.of A) p).symm.commRingCatIsoToRingEquiv
    (Scheme.Spec.residueFieldIso (CommRingCat.of B) q).symm.commRingCatIsoToRingEquiv
  apply Ideal.ResidueField.ringHom_ext
  ext a
  change (Spec.map f).residueFieldMap q ((Scheme.Spec.residueFieldIso (CommRingCat.of A) p).inv
      (algebraMap A p.asIdeal.ResidueField a)) =
    (Scheme.Spec.residueFieldIso (CommRingCat.of B) q).inv
      (algebraMap p.asIdeal.ResidueField q.asIdeal.ResidueField (algebraMap A p.asIdeal.ResidueField a))
  rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply A B q.asIdeal.ResidueField]
  exact ConcreteCategory.congr_hom (residue_square (A := A) q) a

/-- On a finite algebra over a local ring this inertia degree is the finite
degree used in the local norm/length formula. -/
theorem spec_residueDegree_eq_branchDegree [IsLocalRing A] [Module.Finite A B] (q : MaximalSpectrum B) :
    (Spec.map (CommRingCat.ofHom (algebraMap A B))).residueDegree q.toPrimeSpectrum =
      branchDegree (A := A) q := by
  rw [spec_residueDegree_eq_inertiaDeg]
  let := maximal_liesOver (A := A) q
  exact Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal A) q.asIdeal

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # Comparison of the residue field of the maximal ideal and of a local ring

The previous public declarations are extracted unchanged from the prime-curve
tame-symbol module so that the canonical equivalence can be shared.
-/
@[expose] public noncomputable section
open IsLocalRing
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame

/-- The residue field of the maximal *prime* in a local ring is its own ordinary residue field. -/
def closedResidueModel (S : Type*) [CommRing S] [IsLocalRing S] :
    (maximalIdeal S).ResidueField ≃+* ResidueField S :=
  (RingEquiv.ofBijective (algebraMap (S ⧸ maximalIdeal S) (maximalIdeal S).ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField _)).symm

theorem closedResidueModel_map {S : Type*} [CommRing S] [IsLocalRing S] (a : S) :
    closedResidueModel S (algebraMap S (maximalIdeal S).ResidueField a) = residue S a := by
  apply (closedResidueModel S).symm.injective
  rw [RingEquiv.symm_apply_apply]
  exact IsScalarTower.algebraMap_apply S (S ⧸ maximalIdeal S) (maximalIdeal S).ResidueField a

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame

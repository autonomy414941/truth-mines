/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.Deformation.NormalCoordinateExtension
public import Mathlib.RingTheory.Regular.RegularSequence

/-! # The canonical normal bundle of an immersion cut out by a regular sequence

For every finite regular sequence over an arbitrary commutative ring the symmetric
algebra of the conormal module is canonically the associated graded algebra of its ideal.
The map is the intrinsic map sending a conormal section to its initial form. -/

@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R : Type u} [CommRing R]

theorem lastEquation_regular (rs : List R) (x : R)
    (h : RingTheory.Sequence.IsWeaklyRegular R (rs ++ [x])) :
    IsRegular (Ideal.Quotient.mk (Ideal.ofList rs) x) := by
  let J := Ideal.ofList rs
  have hs := ((RingTheory.Sequence.isWeaklyRegular_append_iff R rs [x]).mp h).2
  rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hs
  have he : J • (⊤ : Submodule R R) = J :=
    (Ideal.smul_eq_mul J (⊤ : Ideal R)).trans (Ideal.mul_top J)
  change IsSMulRegular (R ⧸ (J • (⊤ : Submodule R R))) x at hs
  rw [he] at hs
  apply (Commute.isRegular_iff (fun z ↦ mul_comm _ z)).mpr
  intro a b hab
  apply hs
  change x • a = x • b
  rw [← IsScalarTower.algebraMap_smul (R ⧸ J) x a, ← IsScalarTower.algebraMap_smul (R ⧸ J) x b]
  exact hab

/-- Genuine polynomial coordinates over the closed subscheme in every codimension, not
requiring a field, reducedness, or Noetherianity. -/
theorem exists_regularSequence_coordinates (rs : List R)
    (h : RingTheory.Sequence.IsWeaklyRegular R rs) :
    Nonempty (NormalCoordinates (Ideal.ofList rs) rs.length) := by
  induction rs using List.reverseRecOn with
  | nil =>
    simpa using (show Nonempty (NormalCoordinates (⊥ : Ideal R) 0) from ⟨emptyNormalCoordinates⟩)
  | append_singleton rs x ih =>
    obtain ⟨c⟩ := ih (((RingTheory.Sequence.isWeaklyRegular_append_iff R rs [x]).mp h).1)
    simpa [Ideal.ofList_singleton] using
      (show Nonempty (NormalCoordinates (Ideal.ofList rs ⊔ Ideal.span (singleton x : Set R)) (rs.length+1)) from
        ⟨NormalCoordinates.extend (Ideal.ofList rs) x c (lastEquation_regular rs x h)⟩)

/-- The canonical normal-cone map is an isomorphism for the ideal of any regular sequence,
indeed any weakly regular sequence (allowing the final quotient to vanish). -/
def regularSequenceNormalBundleEquiv (rs : List R) (h : RingTheory.Sequence.IsWeaklyRegular R rs) :
    SymmetricAlgebra (R ⧸ Ideal.ofList rs) (Ideal.ofList rs).Cotangent ≃ₐ[R ⧸ Ideal.ofList rs]
      normalRing (Ideal.ofList rs) :=
  (Classical.choice (exists_regularSequence_coordinates rs h)).intrinsic

@[simp] theorem regularSequenceNormalBundleEquiv_apply (rs : List R) (h : RingTheory.Sequence.IsWeaklyRegular R rs)
    (u : SymmetricAlgebra (R ⧸ Ideal.ofList rs) (Ideal.ofList rs).Cotangent) :
    regularSequenceNormalBundleEquiv rs h u = normalSymmetricPresentation (Ideal.ofList rs) u := rfl

end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
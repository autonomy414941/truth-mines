/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ClosedStalkMultiplicity
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # Codimension of the nonzero multiplicities of a principal zero scheme
The quotient by a regular local equation can have positive finite length
only at a codimension-one point. Krull's height theorem controls the
upper bound even on nonregular ambient schemes. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Module Order
namespace TruthMines.Core.Geometry.EtaleMotives
universe u

theorem length_quotient_unit_zero {R : Type*} [CommRing R] (a : R) (hu : IsUnit a) :
    length R (R ⧸ Ideal.span {a}) = 0 := by
  rw [Ideal.span_singleton_eq_top.mpr hu]
  apply Module.length_eq_zero

theorem principal_finite_multiplicity_dimension {R : Type*} [CommRing R] [IsLocalRing R]
    [IsDomain R] [IsNoetherianRing R] {a : R} (ha : a ≠ 0)
    (hn : (length R (R ⧸ Ideal.span {a})).toNat ≠ 0) : ringKrullDim R = 1 := by
  let I := Ideal.span {a}
  have hu : ¬ IsUnit a := by
    intro hv
    exact hn (by rw [length_quotient_unit_zero a hv]; rfl)
  have hi : I ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hu
  have hfin : length R (R ⧸ I) ≠ ⊤ := fun ht ↦ hn (by change (length R (R ⧸ I)).toNat = 0; rw [ht]; rfl)
  have hlen : length (R ⧸ I) (R ⧸ I) ≠ ⊤ := by
    rw [← Module.length_eq_of_surjective (S := R) (R := R ⧸ I) (M := R ⧸ I) Ideal.Quotient.mk_surjective]
    exact hfin
  have hart := (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hlen)).2
  have hd := Ring.krullDimLE_iff.mp (isArtinianRing_iff_krullDimLE_zero.mp hart)
  have hr : ({a} : Set R) ⊆ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact Set.singleton_subset_iff.mpr (show a ∈ maximalIdeal R from hu)
  have hle := ringKrullDim_le_ringKrullDim_quotient_add_encard ({a} : Set R) hr
  have hlo := Ideal.height_le_ringKrullDim_of_ne_top hi
  have hI : I.height = 1 := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr ha) hu
  apply le_antisymm _ (by simpa only [hI,WithBot.coe_one] using hlo)
  change ringKrullDim (R ⧸ I) ≤ 0 at hd
  calc
    ringKrullDim R ≤ ringKrullDim (R ⧸ I) + 1 := by simpa only [Set.encard_singleton,WithBot.coe_one] using hle
    _ ≤ 0 + 1 := add_le_add_left hd _
    _ = _ := zero_add _

end TruthMines.Core.Geometry.EtaleMotives

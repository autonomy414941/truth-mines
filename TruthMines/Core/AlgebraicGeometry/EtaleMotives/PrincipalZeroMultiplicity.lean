/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedStalkMultiplicity
public import Mathlib.RingTheory.KrullDimension.Regular

/-! # Codimension of the nonzero multiplicities of a principal zero scheme
The quotient by a regular local equation can have positive finite length
only at a codimension-one point. Krull's height theorem controls the
upper bound even on nonregular ambient schemes. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Module Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u

theorem length_quotient_unit_zero {R : Type*} [CommRing R] (a : R) (hu : IsUnit a) :
    length R (R ⧸ Ideal.span {a}) = 0 := by
  rw [Ideal.span_singleton_eq_top.mpr hu]
  apply Module.length_eq_zero

theorem regular_finite_multiplicity_dimension {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {a : R} (ha : a ∈ nonZeroDivisors R)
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
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hi
  have hz : ringKrullDim (R ⧸ I) = 0 := le_antisymm hd ringKrullDim_nonneg_of_nontrivial
  have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    ha (show a ∈ maximalIdeal R from hu)
  change ringKrullDim (R ⧸ I) + 1 = ringKrullDim R at h
  simpa only [hz,zero_add] using h.symm

theorem principal_finite_multiplicity_dimension {R : Type*} [CommRing R] [IsLocalRing R]
    [IsDomain R] [IsNoetherianRing R] {a : R} (ha : a ≠ 0)
    (hn : (length R (R ⧸ Ideal.span {a})).toNat ≠ 0) : ringKrullDim R = 1 :=
  regular_finite_multiplicity_dimension (mem_nonZeroDivisors_iff_ne_zero.mpr ha) hn

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

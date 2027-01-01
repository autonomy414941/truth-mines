/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperEquationSymmetry
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.LocalRing.Quotient

/-! # Local commutativity of proper principal intersections
Two nonzero equations meeting only at the closed point of a Noetherian
integral local surface have the same iterated intersection number in either
order. The formula retains the actual generic lengths of the components
and measures the order on each reduced branch. -/

@[expose] public section
open Module IsLocalRing
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
noncomputable section
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]

theorem principalQuotient_dimension_one (hd : ringKrullDim R = 2) {a : R}
    (ha : a ≠ 0) (hma : a ∈ maximalIdeal R) :
    ringKrullDim (R ⧸ Ideal.span {a}) = 1 := by
  have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr ha) hma
  rw [hd] at h
  apply le_antisymm
  · apply ENat.WithBot.add_le_add_one_right_iff.mp
    simpa only [one_add_one_eq_two] using h.le
  · apply ENat.WithBot.add_le_add_one_right_iff.mp
    simpa only [one_add_one_eq_two] using h.ge

theorem properParameter_avoids_components {a b : R} (hd : ringKrullDim R = 2)
    (ha : a ≠ 0) (hma : a ∈ maximalIdeal R)
    (hab : ∀ P : Ideal R, P.IsPrime → a ∈ P → b ∈ P → P.IsMaximal) :
    ∀ q ∈ minimalPrimes (R ⧸ Ideal.span {a}), Ideal.Quotient.mk (Ideal.span {a}) b ∉ q := by
  let I : Ideal R := Ideal.span {a}
  have hI : I ≠ ⊤ := fun ht ↦ (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (top_le_iff.mp (ht ▸ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hma) : I ≤ maximalIdeal R)))
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let S := R ⧸ I
  let f := Ideal.Quotient.mk I
  intro q hq hb
  have hp := hq.isPrime
  letI : q.IsPrime := hp
  have hm := hab (q.comap f) (hp.comap f) (show f a ∈ q by
    rw [show f a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))]
    exact q.zero_mem) hb
  have ht := Ideal.map_eq_top_or_isMaximal_of_surjective f Ideal.Quotient.mk_surjective hm
  rw [Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective] at ht
  have hm' := ht.resolve_left hp.ne_top
  have h0 := Ideal.height_eq_zero_iff.mpr hq
  have hh : q = maximalIdeal S := IsLocalRing.eq_maximalIdeal hm'
  have hs := principalQuotient_dimension_one hd ha hma
  have hz : ringKrullDim S = 0 :=
    (IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)).symm.trans (by simpa [← hh,h0])
  exact zero_ne_one (hz.symm.trans hs)

section
open scoped Classical
local instance {A : Type*} [CommRing A] [IsNoetherianRing A] : Fintype (minimalPrimes A) :=
  (minimalPrimes.finite_of_isNoetherianRing A).fintype

/-- Branch formula: generic multiplicity of the equation divisor times
the order on its reduced irreducible component. The local ring of the
divisor need not be reduced or Cohen–Macaulay. -/
def principalIntersectionBranches (a b : R) : ℤ :=
  ∑ p : minimalPrimes (modEqn a),
    ((localRingMultiplicity ⟨p.1,p.2.isPrime⟩).toNat : ℤ) *
      ((Ring.ord ((modEqn a) ⧸ p.1) (Ideal.Quotient.mk p.1 (Ideal.Quotient.mk (Ideal.span {a}) b))).toNat : ℤ)

set_option backward.isDefEq.respectTransparency false in
theorem principalIntersectionBranches_eq_index {a b : R} (hd : ringKrullDim R = 2)
    (ha : a ≠ 0) (hma : a ∈ maximalIdeal R)
    (hab : ∀ P : Ideal R, P.IsPrime → a ∈ P → b ∈ P → P.IsMaximal) :
    principalIntersectionBranches a b = localEquationIndex b (modEqn a) := by
  have : Ring.KrullDimLE 1 (modEqn a) := Ring.krullDimLE_iff.mpr (by
    change ringKrullDim (R ⧸ Ideal.span {a}) ≤ 1
    rw [principalQuotient_dimension_one hd ha hma])
  have h := localParameterIndex_associativity (Ideal.Quotient.mk (Ideal.span {a}) b)
    (properParameter_avoids_components hd ha hma hab) (modEqn a)
  rw [localEquationIndex_algebraMap_surjective (S := modEqn a) Ideal.Quotient.mk_surjective]
  simp only [localComponentLength_ring] at h
  unfold principalIntersectionBranches
  convert h.symm using 1

/-- Local commutativity of proper intersection of two Cartier equations
on a Noetherian integral surface. The properness condition says exactly
that their only common prime at this closed point is maximal. -/
theorem properPrincipalIntersection_comm {a b : R} (hd : ringKrullDim R = 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hma : a ∈ maximalIdeal R) (hmb : b ∈ maximalIdeal R)
    (hab : ∀ P : Ideal R, P.IsPrime → a ∈ P → b ∈ P → P.IsMaximal) :
    principalIntersectionBranches a b = principalIntersectionBranches b a := by
  rw [principalIntersectionBranches_eq_index hd ha hma hab,
      principalIntersectionBranches_eq_index hd hb hmb (fun P hP hb' ha' ↦ hab P hP ha' hb')]
  exact iteratedEquationIndex_swap ha hb

end
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalIntersectionResidues
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperFractionPresentation

/-! # Meromorphic intersection on a local surface
Both signs of each rational equation are retained. At a height-one prime
the first coefficient is the difference of the two localization lengths;
the second is the difference of the two quotient-ring orders. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory IsLocalRing Module Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u v
variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem maximal_of_no_common_divisor {a b : R} (ha : a ≠ 0) (hd : ringKrullDim R = 2)
    (hab : ∀ p : PrimeSpectrum R, p.asIdeal.height = 1 → a ∈ p.asIdeal → b ∉ p.asIdeal)
    (P : Ideal R) (hP : P.IsPrime) (hpa : a ∈ P) (hpb : b ∈ P) : P.IsMaximal := by
  by_contra hh
  have hl := IsLocalRing.le_maximalIdeal hP.ne_top
  have hn : P ≠ maximalIdeal R := fun h ↦ hh (h ▸ maximalIdeal.isMaximal R)
  have hb := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hl hn)
  have hm : (maximalIdeal R).height = 2 := by
    apply WithBot.coe_injective
    exact (IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)).trans hd
  rw [hm] at hb
  have hu : P.height ≤ 1 :=
    (WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp (by simpa only [one_add_one_eq_two] using hb)
  have hlow := (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr ha)).trans (Ideal.height_mono (P.span_singleton_le_iff_mem.mpr hpa))
  exact hab ⟨P,hP⟩ (hu.antisymm hlow) hpa hpb

private theorem principalBranchTerm_zero_unit (p : PrimeSpectrum R) {a b : R} (h : IsUnit a ∨ IsUnit b) :
    principalBranchTerm p a b = 0 := by
  rcases h with ha | hb
  · simp [principalBranchTerm,Ring.ord,length_quotient_unit_zero _ (ha.map (algebraMap R (Localization.AtPrime p.asIdeal)))]
  · simp [principalBranchTerm,Ring.ord,length_quotient_unit_zero _ (hb.map (Ideal.Quotient.mk p.asIdeal))]

private theorem primeSum_symm (hd : ringKrullDim R = 2) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ p : PrimeSpectrum R, p.asIdeal.height = 1 → a ∈ p.asIdeal → b ∉ p.asIdeal)
    (S : Finset (PrimeSpectrum R)) (hs : ∀ p ∈ S, p.asIdeal.height = 1)
    (hS : ∀ p : PrimeSpectrum R, p.asIdeal.height = 1 → a ∈ p.asIdeal ∨ b ∈ p.asIdeal → p ∈ S) :
    ∑ p ∈ S, principalBranchTerm p a b = ∑ p ∈ S, principalBranchTerm p b a := by
  by_cases ua : IsUnit a
  · simp only [principalBranchTerm_zero_unit _ (Or.inl ua),principalBranchTerm_zero_unit _ (Or.inr ua)]
  by_cases ub : IsUnit b
  · simp only [principalBranchTerm_zero_unit _ (Or.inr ub),principalBranchTerm_zero_unit _ (Or.inl ub)]
  rw [← principalIntersectionBranches_eq_primeSum ha b S hs (fun p h k ↦ hS p h (Or.inl k)),
    ← principalIntersectionBranches_eq_primeSum hb a S hs (fun p h k ↦ hS p h (Or.inr k))]
  exact properPrincipalIntersection_comm hd ha hb ua ub (maximal_of_no_common_divisor ha hd hab)

/-- The signed local order product for the fractions a/b and c/d.
Only primes with a nonzero first weight contribute; at each of them c
and d are required to avoid the prime in the reciprocity theorem. -/
def signedMeromorphicBranchTerm (p : PrimeSpectrum R) (a b c d : R) : ℤ :=
  (((Ring.ord (Localization.AtPrime p.asIdeal) (algebraMap R _ a)).toNat : ℤ) -
   ((Ring.ord (Localization.AtPrime p.asIdeal) (algebraMap R _ b)).toNat : ℤ)) *
  (((Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk _ c)).toNat : ℤ) -
   ((Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk _ d)).toNat : ℤ))

/-- Commutativity for two signed meromorphic equations admitting a presentation
with disjoint codimension-one numerator/denominator loci. This is an equality
of the intrinsic localized branch length expressions, before Chow quotient. -/
theorem signedMeromorphicIntersection_comm (hd : ringKrullDim R = 2)
    {a b c d : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd' : d ≠ 0)
    (hproper : ∀ p : PrimeSpectrum R, p.asIdeal.height = 1 →
      a ∈ p.asIdeal ∨ b ∈ p.asIdeal → c ∉ p.asIdeal ∧ d ∉ p.asIdeal)
    (S : Finset (PrimeSpectrum R)) (hs : ∀ p ∈ S, p.asIdeal.height = 1)
    (hS : ∀ p : PrimeSpectrum R, p.asIdeal.height = 1 →
      a ∈ p.asIdeal ∨ b ∈ p.asIdeal ∨ c ∈ p.asIdeal ∨ d ∈ p.asIdeal → p ∈ S) :
    ∑ p ∈ S, signedMeromorphicBranchTerm p a b c d =
    ∑ p ∈ S, signedMeromorphicBranchTerm p c d a b := by
  have e₁ := primeSum_symm hd ha hc (fun p h h' ↦ (hproper p h (Or.inl h')).1) S hs
    (fun p h h' ↦ hS p h (by tauto))
  have e₂ := primeSum_symm hd ha hd' (fun p h h' ↦ (hproper p h (Or.inl h')).2) S hs
    (fun p h h' ↦ hS p h (by tauto))
  have e₃ := primeSum_symm hd hb hc (fun p h h' ↦ (hproper p h (Or.inr h')).1) S hs
    (fun p h h' ↦ hS p h (by tauto))
  have e₄ := primeSum_symm hd hb hd' (fun p h h' ↦ (hproper p h (Or.inr h')).2) S hs
    (fun p h h' ↦ hS p h (by tauto))
  have expand (p : PrimeSpectrum R) (a b c d : R) :
      signedMeromorphicBranchTerm p a b c d =
        (principalBranchTerm p a c - principalBranchTerm p a d) -
          (principalBranchTerm p b c - principalBranchTerm p b d) := by
    unfold signedMeromorphicBranchTerm principalBranchTerm
    ring
  simp_rw [expand,Finset.sum_sub_distrib]
  omega

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

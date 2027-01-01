/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CartierFractionAvoidance

/-! # Proper simultaneous presentations for meromorphic equations
If two rational functions have disjoint nonunit loci in height one, one
can represent them by four ring elements such that each cross-pair of
principal divisors meets properly. No assumption of factoriality or normality
is used, and there is no infinite-residue-field restriction. -/

@[expose] public noncomputable section
open Set
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u v
variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]

theorem finite_heightOne_through_equation {a : R} (ha : a ≠ 0) :
    {p : PrimeSpectrum R | p.asIdeal.height = 1 ∧ a ∈ p.asIdeal}.Finite := by
  let I : Ideal R := Ideal.span {a}
  have hi : Function.Injective (PrimeSpectrum.asIdeal (R := R)) := fun _ _ ↦ PrimeSpectrum.ext
  apply (I.finite_minimalPrimes_of_isNoetherianRing R |>.preimage hi.injOn).subset
  intro p hp
  obtain ⟨hh,hm⟩ := hp
  apply Ideal.mem_minimalPrimes_of_height_le (p.asIdeal.span_singleton_le_iff_mem.mpr hm)
  change p.asIdeal.height ≤ _
  rw [hh]
  exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr ha)

theorem localFractionUnit_of_presentation (p : PrimeSpectrum R) (a b : R)
    (ha : a ∉ p.asIdeal) (hb : b ∉ p.asIdeal) :
    isLocalFractionUnit p (algebraMap R K a / algebraMap R K b) := by
  let m := algebraMap R K
  have inj := IsFractionRing.injective R K
  have ha0 : m a ≠ 0 := (map_ne_zero_iff _ inj).mpr (fun h ↦ ha (h ▸ p.asIdeal.zero_mem))
  have hb0 : m b ≠ 0 := (map_ne_zero_iff _ inj).mpr (fun h ↦ hb (h ▸ p.asIdeal.zero_mem))
  apply (isLocalFractionUnit_iff p (div_ne_zero ha0 hb0)).mpr
  exact ⟨⟨a,b,hb,div_eq_mul_inv _ _⟩,⟨b,a,ha,by rw [inv_div,div_eq_mul_inv]⟩⟩

theorem finite_heightOne_nonunit (x : K) (hx : x ≠ 0) :
    {p : PrimeSpectrum R | p.asIdeal.height = 1 ∧ ¬ isLocalFractionUnit p x}.Finite := by
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective (A := R) x
  have ha : a ≠ 0 := fun h ↦ hx (by rw [← hab,h,map_zero,zero_div])
  apply ((finite_heightOne_through_equation ha).union
    (finite_heightOne_through_equation (mem_nonZeroDivisors_iff_ne_zero.mp hb))).subset
  intro p hp
  obtain ⟨hh,hn⟩ := hp
  by_cases hpa : a ∈ p.asIdeal
  · exact Or.inl ⟨hh,hpa⟩
  · have hpb : b ∈ p.asIdeal := by
      by_contra h
      exact hn (hab ▸ localFractionUnit_of_presentation p a b hpa h)
    exact Or.inr ⟨hh,hpb⟩

/-- Moving denominators into proper position simultaneously for two rational
functions whose genuine nonunit loci in codimension one are disjoint. -/
theorem properFractionPairPresentation (x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ p : PrimeSpectrum R, p.asIdeal.height = 1 → isLocalFractionUnit p x ∨ isLocalFractionUnit p y) :
    ∃ a b c d : R, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      algebraMap R K a / algebraMap R K b = x ∧ algebraMap R K c / algebraMap R K d = y ∧
      ∀ p : PrimeSpectrum R, p.asIdeal.height = 1 →
        (a ∈ p.asIdeal ∨ b ∈ p.asIdeal) → c ∉ p.asIdeal ∧ d ∉ p.asIdeal := by
  let B := {p : PrimeSpectrum R | p.asIdeal.height = 1 ∧ ¬ isLocalFractionUnit p y}
  obtain ⟨a,b,ha,hb,hab,havoid⟩ := avoid_primes_fraction x hx B (finite_heightOne_nonunit y hy)
    (fun p hp ↦ (h p hp.1).resolve_right hp.2)
  let C := {p : PrimeSpectrum R | p.asIdeal.height = 1 ∧ a ∈ p.asIdeal} ∪
    {p : PrimeSpectrum R | p.asIdeal.height = 1 ∧ b ∈ p.asIdeal}
  have hv (p : PrimeSpectrum R) (hp : p ∈ C) : isLocalFractionUnit p y := by
    by_contra hn
    rcases hp with ⟨hh,hm⟩ | ⟨hh,hm⟩
    · exact (havoid p ⟨hh,hn⟩).1 hm
    · exact (havoid p ⟨hh,hn⟩).2 hm
  obtain ⟨c,d,hc,hd,hcd,he⟩ := avoid_primes_fraction y hy C
    ((finite_heightOne_through_equation ha).union (finite_heightOne_through_equation hb)) hv
  exact ⟨a,b,c,d,ha,hb,hc,hd,hab,hcd,fun p hh hp ↦ he p
    (hp.elim (fun h ↦ Or.inl ⟨hh,h⟩) (fun h ↦ Or.inr ⟨hh,h⟩))⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

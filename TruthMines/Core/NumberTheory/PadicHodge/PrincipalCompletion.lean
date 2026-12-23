module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Completion along a principal maximal ideal

* `isDiscreteValuationRing_of_isAdicComplete`: a ring which is complete for a principal maximal
  ideal with a generator that is not nilpotent is a discrete valuation ring.
* `isDiscreteValuationRing_adicCompletion`: the completion of a domain along a nonzero principal
  maximal ideal is a discrete valuation ring.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal

section Complete

variable {B : Type*} [CommRing B] {b : B} [hmax : (span {b}).IsMaximal]
  [hcomp : IsAdicComplete (span {b}) B]

/-- Every nonzero element is a power of the generator times a unit. -/
theorem exists_eq_pow_mul_unit {x : B} (hx : x ≠ 0) : ∃ (n : ℕ) (u : Bˣ), x = b ^ n * u := by
  classical
  have hloc : IsLocalRing B := isLocalRing_of_isAdicComplete_maximal (span {b})
  have hex : ∃ n, ¬ b ^ n ∣ x := by
    by_contra! h
    refine hx (hcomp.toIsHausdorff.haus x fun n => ?_)
    rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton, sub_zero]
    exact h n
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hex
    rw [h0, pow_zero] at this
    exact this (one_dvd x)
  obtain ⟨u, hu⟩ : b ^ k ∣ x := not_not.1 (Nat.find_min hex (m := k) (by omega))
  have hunit : IsUnit u := by
    by_contra hnu
    have hmem : u ∈ span {b} := by
      rw [IsLocalRing.eq_maximalIdeal hmax]
      exact hnu
    obtain ⟨v, rfl⟩ := mem_span_singleton.1 hmem
    refine Nat.find_spec hex ?_
    rw [hk, hu]
    exact ⟨v, by ring⟩
  exact ⟨k, hunit.unit, hu⟩

variable (b) in
include hmax hcomp in
/-- A ring complete along a principal maximal ideal with nonnilpotent generator is a domain. -/
theorem isDomain_of_isAdicComplete (hb : ¬ IsNilpotent b) : IsDomain B := by
  have : Nontrivial B := ⟨b, 0, fun h => hb (h ▸ IsNilpotent.zero)⟩
  have : NoZeroDivisors B := ⟨fun {x y} hxy => by
    by_contra! h
    obtain ⟨n, u, rfl⟩ := exists_eq_pow_mul_unit (b := b) h.1
    obtain ⟨m, v, rfl⟩ := exists_eq_pow_mul_unit (b := b) h.2
    refine hb ⟨n + m, ?_⟩
    have : b ^ (n + m) * ((u * v : Bˣ) : B) = 0 := by
      rw [← hxy, Units.val_mul]
      ring
    exact (Units.mul_left_eq_zero _).1 this⟩
  exact NoZeroDivisors.to_isDomain B

omit hcomp in
theorem irreducible_of_isMaximal [IsDomain B] (hb : b ≠ 0) : Irreducible b :=
  ((span_singleton_prime hb).1 hmax.isPrime).irreducible

variable (b) in
include hmax hcomp in
/-- A domain complete along a nonzero principal maximal ideal is a discrete valuation ring. -/
theorem isDiscreteValuationRing_of_isAdicComplete [IsDomain B] (hb : b ≠ 0) :
    IsDiscreteValuationRing B :=
  .ofHasUnitMulPowIrreducibleFactorization ⟨b, irreducible_of_isMaximal hb, fun hx => by
    obtain ⟨n, u, hu⟩ := exists_eq_pow_mul_unit (b := b) hx
    exact ⟨n, u, hu.symm⟩⟩

end Complete

section Completion

variable {A : Type*} [CommRing A] {I : Ideal A} {a : A}

theorem map_eq_span_of_eq_span {S : Type*} [CommRing S] (f : A →+* S) (hI : I = span {a}) :
    I.map f = span {f a} := by
  rw [hI, map_span, Set.image_singleton]

theorem isAdicComplete_span_algebraMap (hI : I = span {a}) :
    IsAdicComplete (span {algebraMap A (AdicCompletion I A) a}) (AdicCompletion I A) := by
  rw [← map_eq_span_of_eq_span _ hI]
  exact AdicCompletion.isAdicComplete_self I ⟨{a}, by simp [hI]⟩

theorem isMaximal_span_algebraMap [I.IsMaximal] (hI : I = span {a}) :
    (span {algebraMap A (AdicCompletion I A) a}).IsMaximal := by
  rw [← map_eq_span_of_eq_span _ hI]
  exact AdicCompletion.isMaximal_map_of_le I I le_rfl ⟨{a}, by simp [hI]⟩

theorem not_isNilpotent_algebraMap [IsDomain A] (hne : I ≠ ⊤) (hI : I = span {a}) (ha : a ≠ 0) :
    ¬ IsNilpotent (algebraMap A (AdicCompletion I A) a) := by
  rintro ⟨n, hn⟩
  have h1 : (Ideal.Quotient.mk (I ^ (n + 1))) (a ^ n) = 0 := by
    have := congrArg (AdicCompletion.evalₐ I (n + 1)) hn
    rwa [← map_pow, AlgHom.commutes, map_zero] at this
  rw [Ideal.Quotient.eq_zero_iff_mem, hI, span_singleton_pow, mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  refine hne (hI.trans (span_singleton_eq_top.2 (IsUnit.of_mul_eq_one c ?_)))
  refine mul_left_cancel₀ (pow_ne_zero n ha) ?_
  rw [mul_one]
  calc a ^ n * (a * c) = a ^ (n + 1) * c := by ring
    _ = a ^ n := hc.symm

theorem isDomain_adicCompletion [IsDomain A] [hmax : I.IsMaximal] (hI : I = span {a})
    (ha : a ≠ 0) : IsDomain (AdicCompletion I A) :=
  have := isMaximal_span_algebraMap hI
  have := isAdicComplete_span_algebraMap hI
  isDomain_of_isAdicComplete _ (not_isNilpotent_algebraMap hmax.ne_top hI ha)

theorem algebraMap_adicCompletion_ne_zero [IsDomain A] [hmax : I.IsMaximal] (hI : I = span {a})
    (ha : a ≠ 0) : algebraMap A (AdicCompletion I A) a ≠ 0 := fun h =>
  not_isNilpotent_algebraMap hmax.ne_top hI ha (h ▸ IsNilpotent.zero)

/-- The completion of a domain along a nonzero principal maximal ideal is a discrete valuation
ring. -/
theorem isDiscreteValuationRing_adicCompletion [IsDomain A] [I.IsMaximal]
    [IsDomain (AdicCompletion I A)] (hI : I = span {a}) (ha : a ≠ 0) :
    IsDiscreteValuationRing (AdicCompletion I A) :=
  have := isMaximal_span_algebraMap hI
  have := isAdicComplete_span_algebraMap hI
  isDiscreteValuationRing_of_isAdicComplete _ (algebraMap_adicCompletion_ne_zero hI ha)

end Completion

end TruthMines.Core.NumberTheory.PadicHodge

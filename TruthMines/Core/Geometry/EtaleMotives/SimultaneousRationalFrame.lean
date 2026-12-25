/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProperFractionPresentation
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # Simultaneous choice of a frame at finitely many divisors
Distinct height-one primes are incomparable. Residue interpolation therefore
works over any ground field: one common section can be chosen to have a
nonzero coordinate in all the specified one-dimensional fibres. -/

@[expose] public noncomputable section
open Set
namespace TruthMines.Core.Geometry.EtaleMotives
universe u v
variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

private theorem heightOne_incomparable {p q : PrimeSpectrum R} (hp : p.asIdeal.height = 1)
    (hq : q.asIdeal.height = 1) (hpq : p ≠ q) : ¬ p.asIdeal ≤ q.asIdeal := by
  intro h
  have hlt : p.asIdeal < q.asIdeal := lt_of_le_of_ne h (fun he ↦ hpq (PrimeSpectrum.ext he))
  have hh := Ideal.height_strict_mono_of_isPrime hlt
  rw [hp,hq] at hh
  exact (lt_irrefl _) hh

private theorem heightOne_separator (P : Finset (PrimeSpectrum R)) (hP : ∀ p ∈ P, p.asIdeal.height = 1)
    (p : PrimeSpectrum R) (hp : p ∈ P) :
    ∃ c : R, c ∉ p.asIdeal ∧ ∀ q ∈ P, q ≠ p → c ∈ q.asIdeal := by
  classical
  have hsep (q : {q // q ∈ P.erase p}) : ∃ c : R, c ∈ q.val.asIdeal ∧ c ∉ p.asIdeal := by
    apply Set.not_subset.mp
    exact heightOne_incomparable (hP _ (Finset.mem_of_mem_erase q.prop)) (hP _ hp) (Finset.ne_of_mem_erase q.prop)
  choose a ha hb using hsep
  refine ⟨∏ q : {q // q ∈ P.erase p}, a q,?_,?_⟩
  · intro hh
    obtain ⟨q,_,hm⟩ := p.isPrime.prod_mem_iff.mp hh
    exact hb q hm
  · intro q hq hqp
    let i : {q // q ∈ P.erase p} := ⟨q,Finset.mem_erase.mpr ⟨hqp,hq⟩⟩
    exact q.asIdeal.prod_mem (Finset.mem_univ i) (ha i)

/-- Finite avoidance in actual residue fields. The input coordinate maps
are the evaluations of sections in chosen local frames, and only pointwise
existence is needed. The conclusion picks one section for all primes. -/
theorem exists_common_nonzero_residue (P : Finset (PrimeSpectrum R)) (hP : ∀ p ∈ P, p.asIdeal.height = 1)
    (v : (p : P) → M →ₗ[R] p.val.asIdeal.ResidueField)
    (h : ∀ p : P, ∃ m : M, v p m ≠ 0) :
    ∃ m : M, ∀ p : P, v p m ≠ 0 := by
  classical
  choose a ha using h
  have hc (p : P) := heightOne_separator P hP p.val p.prop
  choose c hc₁ hc₂ using hc
  refine ⟨∑ p : P, c p • a p,?_⟩
  intro p
  rw [map_sum,Finset.sum_eq_single p]
  · rw [map_smul,Algebra.smul_def]
    exact mul_ne_zero (fun hx ↦ hc₁ p (Ideal.algebraMap_residueField_eq_zero.mp hx)) (ha p)
  · intro q _ hqp
    have hz : algebraMap R p.val.asIdeal.ResidueField (c q) = 0 :=
      Ideal.algebraMap_residueField_eq_zero.mpr (hc₂ q p.val p.prop (fun e ↦ hqp (Subtype.ext e.symm)))
    rw [map_smul,Algebra.smul_def,hz,zero_mul]
  · simp

end TruthMines.Core.Geometry.EtaleMotives

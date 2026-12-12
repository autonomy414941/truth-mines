import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Bunyakovsky's Conjecture: Core Definitions and Equivalences

This module defines the admissibility conditions for Viktor Bunyakovsky's 1857 conjecture over
`ℤ[X]`, establishes the equivalence between `ℤ`-irreducibility and `ℚ`-irreducibility with
primitivity (via Gauss's lemma), proves eventual positivity for positive leading coefficients, and
shows that taking infinitely many prime values is equivalent to taking infinitely many distinct
prime values.
-/

set_option autoImplicit false
set_option linter.dupNamespace false

namespace TruthMines.BunyakovskyConjecture

open Polynomial

/-- A polynomial `f : Polynomial ℤ` has no fixed prime divisor if for every prime `p : ℕ`, there
is some integer `n : ℤ` such that `p` does not divide `f.eval n`. -/
def NoFixedPrimeDivisor (f : Polynomial ℤ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∃ n : ℤ, ¬ ((p : ℤ) ∣ f.eval n)

/-- Bunyakovsky's admissibility conditions for `f : Polynomial ℤ`:
1. `0 < f.natDegree` (non-constant),
2. `0 < f.leadingCoeff` (positive leading coefficient),
3. `Irreducible f` (irreducible over `ℤ`),
4. `NoFixedPrimeDivisor f` (no prime divides all integer values `f(n)`). -/
structure BunyakovskyAdmissible (f : Polynomial ℤ) : Prop where
  deg_pos : 0 < f.natDegree
  leadingCoeff_pos : 0 < f.leadingCoeff
  irreducible : Irreducible f
  no_fixed_prime : NoFixedPrimeDivisor f

/-- `f : Polynomial ℤ` takes infinitely many positive prime values at non-negative integers `n`. -/
def InfinitelyManyPrimeValues (f : Polynomial ℤ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < f.eval (n : ℤ) ∧ Nat.Prime (f.eval (n : ℤ)).natAbs

/-- `f : Polynomial ℤ` takes infinitely many distinct positive prime values. -/
def InfinitelyManyDistinctPrimeValues (f : Polynomial ℤ) : Prop :=
  Set.Infinite {p : ℕ | Nat.Prime p ∧ ∃ n : ℕ, f.eval (n : ℤ) = (p : ℤ)}

/-- Bunyakovsky's Conjecture (1857): every admissible integer polynomial takes infinitely many
positive prime values. -/
def BunyakovskyConjecture : Prop :=
  ∀ f : Polynomial ℤ, BunyakovskyAdmissible f → InfinitelyManyPrimeValues f

/-- Stronger-looking form of Bunyakovsky's Conjecture requiring infinitely many distinct prime
values. -/
def BunyakovskyConjectureDistinct : Prop :=
  ∀ f : Polynomial ℤ, BunyakovskyAdmissible f → InfinitelyManyDistinctPrimeValues f

theorem bunyakovskyAdmissible_ne_zero {f : Polynomial ℤ} (hf : BunyakovskyAdmissible f) :
    f ≠ 0 := by
  intro h0
  have h := hf.deg_pos
  simp [h0] at h

theorem bunyakovskyAdmissible_isPrimitive {f : Polynomial ℤ} (hf : BunyakovskyAdmissible f) :
    f.IsPrimitive := by
  intro r hr
  rcases hr with ⟨q, hq⟩
  rcases hf.irreducible.isUnit_or_isUnit hq with hCr | hq_unit
  · exact Polynomial.isUnit_C.mp hCr
  · exfalso
    have hdeg_q : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
    have hdeg_r : (Polynomial.C r).natDegree = 0 := Polynomial.natDegree_C r
    have hdeg_f : f.natDegree ≤ (Polynomial.C r).natDegree + q.natDegree := by
      rw [hq]
      exact Polynomial.natDegree_mul_le
    have := hf.deg_pos
    omega

theorem bunyakovskyAdmissible_irreducible_rat {f : Polynomial ℤ} (hf : BunyakovskyAdmissible f) :
    Irreducible (f.map (algebraMap ℤ ℚ)) :=
  (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    (bunyakovskyAdmissible_isPrimitive hf)).mp hf.irreducible

theorem bunyakovskyAdmissible_iff_rat {f : Polynomial ℤ} :
    BunyakovskyAdmissible f ↔
      0 < f.natDegree ∧
      0 < f.leadingCoeff ∧
      f.IsPrimitive ∧
      Irreducible (f.map (algebraMap ℤ ℚ)) ∧
      NoFixedPrimeDivisor f := by
  constructor
  · intro hf
    exact ⟨hf.deg_pos, hf.leadingCoeff_pos,
      bunyakovskyAdmissible_isPrimitive hf,
      bunyakovskyAdmissible_irreducible_rat hf,
      hf.no_fixed_prime⟩
  · rintro ⟨hdeg, hlead, hprim, hirrQ, hfixed⟩
    refine ⟨hdeg, hlead, ?_, hfixed⟩
    exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := ℚ) hprim).mpr hirrQ

theorem eval_pos_of_large {f : Polynomial ℤ} (hdeg : 0 < f.natDegree) (hlead : 0 < f.leadingCoeff) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < f.eval (n : ℤ) := by
  classical
  have hsum : ∀ n : ℕ, f.eval (n : ℤ) =
      f.leadingCoeff * (n : ℤ) ^ f.natDegree +
        ∑ i ∈ Finset.range f.natDegree, f.coeff i * (n : ℤ) ^ i := by
    intro n
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  let B : ℕ := ∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs
  refine ⟨B + 1, fun n hn => ?_⟩
  rw [hsum]
  have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
  have hB_le : ∑ i ∈ Finset.range f.natDegree, f.coeff i * (n : ℤ) ^ i ≥
      -(B : ℤ) * (n : ℤ) ^ (f.natDegree - 1) := by
    have h1 : -((B : ℤ) * (n : ℤ) ^ (f.natDegree - 1)) ≤
        ∑ i ∈ Finset.range f.natDegree, f.coeff i * (n : ℤ) ^ i := by
      have h_abs : ∑ i ∈ Finset.range f.natDegree, |f.coeff i * (n : ℤ) ^ i| ≤
          (B : ℤ) * (n : ℤ) ^ (f.natDegree - 1) := by
        calc
          ∑ i ∈ Finset.range f.natDegree, |f.coeff i * (n : ℤ) ^ i|
              = ∑ i ∈ Finset.range f.natDegree, |f.coeff i| * |(n : ℤ) ^ i| := by
                  simp [abs_mul]
          _ ≤ ∑ i ∈ Finset.range f.natDegree, |f.coeff i| * (n : ℤ) ^ (f.natDegree - 1) := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  rw [Finset.mem_range] at hi
                  rw [abs_of_nonneg (pow_nonneg hn_pos.le _)]
                  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  exact pow_le_pow_right₀ (by omega) (by omega)
          _ = (∑ i ∈ Finset.range f.natDegree, |f.coeff i|) * (n : ℤ) ^ (f.natDegree - 1) := by
                  rw [Finset.sum_mul]
          _ = (B : ℤ) * (n : ℤ) ^ (f.natDegree - 1) := by
                  simp [B, Nat.cast_sum]
      linarith [neg_abs_le (∑ i ∈ Finset.range f.natDegree, f.coeff i * (n : ℤ) ^ i),
        Finset.abs_sum_le_sum_abs (f := fun i => f.coeff i * (n : ℤ) ^ i) (s := Finset.range f.natDegree)]
    linarith
  have hpow : (n : ℤ) ^ f.natDegree = (n : ℤ) * (n : ℤ) ^ (f.natDegree - 1) := by
    cases h : f.natDegree with
    | zero => omega
    | succ d => simp [pow_succ']
  have hpow_pos : (0 : ℤ) < (n : ℤ) ^ (f.natDegree - 1) := pow_pos hn_pos _
  have h_main : (B : ℤ) < f.leadingCoeff * (n : ℤ) := by
    have hBn : (B : ℤ) < (n : ℤ) := by omega
    have hln : (n : ℤ) ≤ f.leadingCoeff * (n : ℤ) :=
      le_mul_of_one_le_left hn_pos.le (by omega)
    omega
  nlinarith

theorem infinitelyManyPrimeValues_iff_distinct {f : Polynomial ℤ}
    (hf : BunyakovskyAdmissible f) :
    InfinitelyManyPrimeValues f ↔ InfinitelyManyDistinctPrimeValues f := by
  constructor
  · intro hinf
    rw [InfinitelyManyDistinctPrimeValues, Set.infinite_iff_exists_gt]
    intro M
    have hne : f ≠ 0 := bunyakovskyAdmissible_ne_zero hf
    obtain ⟨N, hN⟩ := eval_pos_of_large hf.deg_pos hf.leadingCoeff_pos
    let S : Finset ℕ := (Finset.range (M + 1)).biUnion fun p =>
      ((f - Polynomial.C (p : ℤ)).roots.toFinset).image Int.natAbs
    let K : ℕ := max N (S.sup id + 1)
    obtain ⟨n, hnK, hn_pos, hn_prime⟩ := hinf K
    refine ⟨(f.eval (n : ℤ)).natAbs, ⟨hn_prime, n, ?_⟩, ?_⟩
    · exact (Int.natAbs_of_nonneg hn_pos.le).symm
    · by_contra hle
      push Not at hle
      have hn_mem_S : n ∈ S := by
        rw [Finset.mem_biUnion]
        refine ⟨(f.eval (n : ℤ)).natAbs, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Finset.mem_image]
        refine ⟨(n : ℤ), ?_, by simp⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots]
        · simp [Int.natAbs_of_nonneg hn_pos.le]
        · intro hsub
          have hdeg_pos := hf.deg_pos
          have hdeg_eq : (f - Polynomial.C ((f.eval (n : ℤ)).natAbs : ℤ)).natDegree =
              f.natDegree := by
            rw [Polynomial.natDegree_sub_C]
          rw [hsub] at hdeg_eq
          simp at hdeg_eq
          omega
      have hn_le_sup : n ≤ S.sup id := Finset.le_sup (f := id) hn_mem_S
      omega
  · intro hdist N
    rw [InfinitelyManyDistinctPrimeValues, Set.infinite_iff_exists_gt] at hdist
    let M : ℕ := ((Finset.range N).image (fun k : ℕ => (f.eval (k : ℤ)).natAbs)).sup id
    obtain ⟨p, ⟨hp_prime, n, hn_eq⟩, hp_gt⟩ := hdist M
    refine ⟨n, ?_, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hp_le : p ≤ M := by
        have hmem : p ∈ (Finset.range N).image (fun k : ℕ => (f.eval (k : ℤ)).natAbs) := by
          rw [Finset.mem_image]
          refine ⟨n, Finset.mem_range.mpr hlt, ?_⟩
          rw [hn_eq]
          simp
        exact Finset.le_sup (f := id) hmem
      omega
    · rw [hn_eq]
      exact_mod_cast hp_prime.pos
    · rw [hn_eq]
      simpa using hp_prime

theorem bunyakovskyConjecture_iff_distinct :
    BunyakovskyConjecture ↔ BunyakovskyConjectureDistinct := by
  constructor
  · intro h f hf
    exact (infinitelyManyPrimeValues_iff_distinct hf).mp (h f hf)
  · intro h f hf
    exact (infinitelyManyPrimeValues_iff_distinct hf).mpr (h f hf)

end TruthMines.BunyakovskyConjecture

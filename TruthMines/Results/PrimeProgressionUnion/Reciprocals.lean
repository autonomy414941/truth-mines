module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.PrimeProgressionUnion

/-! Bounds on the number of large primes at which two different subsets of
primes have the same reciprocal sum. We work with a common denominator
throughout, so no invertibility assumption is needed on its factors. -/

private def num (U S : Finset ℕ) : ℕ :=
  ∑ q ∈ S, ∏ r ∈ U.erase q, r

private theorem mem_of_not_dvd {U S : Finset ℕ} {p : ℕ}
    (hp : p ∈ U) (h : ¬ p ∣ num U S) : p ∈ S := by
  by_contra hn
  apply h
  exact dvd_sum fun q hq => dvd_prod_of_mem id
    (mem_erase.mpr ⟨fun e => hn (e.symm ▸ hq), hp⟩)

private theorem not_dvd_num {U S : Finset ℕ} (hU : ∀ q ∈ U, Nat.Prime q)
    {p : ℕ} (hp : p ∈ U) (hS : p ∈ S) : ¬ p ∣ num U S := by
  unfold num
  rw [← sum_erase_add _ _ hS]
  have h : p ∣ ∑ q ∈ S.erase p, ∏ r ∈ U.erase q, r :=
    dvd_sum fun q hq => dvd_prod_of_mem id
      (mem_erase.mpr ⟨(mem_erase.mp hq).1.symm, hp⟩)
  rw [← Nat.dvd_add_iff_right h]
  intro hd
  obtain ⟨q, hq, hdq⟩ := ((hU p hp).prime.dvd_finsetProd_iff id).mp hd
  exact (mem_erase.mp hq).1 (((hU q (mem_erase.mp hq).2).dvd_iff_eq
    (hU p hp).ne_one).mp hdq)

private theorem num_inj {U S T : Finset ℕ} (hU : ∀ q ∈ U, Nat.Prime q)
    (hs : S ⊆ U) (ht : T ⊆ U) (h : num U S = num U T) : S = T := by
  refine Subset.antisymm (fun p hp => mem_of_not_dvd (hs hp) ?_)
    (fun p hp => mem_of_not_dvd (ht hp) ?_)
  · rw [← h]
    exact not_dvd_num hU (hs hp) hp
  · rw [h]
    exact not_dvd_num hU (ht hp) hp

private theorem num_le {U S : Finset ℕ} {P k : ℕ} (hP : 1 < P)
    (hU : ∀ q ∈ U, q ≤ P ^ 2) (hc : #U ≤ 2*k) (hs : #S = k) :
    num U S ≤ k * P ^ (4*k) := by
  refine (sum_le_card_nsmul S _ (P ^ (4*k)) ?_).trans (by rw [hs, smul_eq_mul])
  intro q _
  calc
    _ ≤ ∏ _r ∈ U.erase q, P ^ 2 :=
      prod_le_prod fun r hr => hU r (mem_of_mem_erase hr)
    _ = P ^ (2 * #(U.erase q)) := by rw [prod_const, pow_mul]
    _ ≤ P ^ (4*k) := Nat.pow_le_pow_right (by omega) (by
      have := card_le_card (erase_subset q U)
      omega)

private theorem num_congr {U S : Finset ℕ} {p : ℕ} {b : ℤ} {j : ℕ → ℤ}
    (hs : S ⊆ U) (hj : ∀ q ∈ S, (p : ℤ) ∣ b - j q * q) :
    (p : ℤ) ∣ b * (num U S : ℤ) - (∑ q ∈ S, j q) * (↑(∏ r ∈ U, r) : ℤ) := by
  unfold num
  rw [Nat.cast_sum, mul_sum, sum_mul, ← sum_sub_distrib]
  apply dvd_sum
  intro q hq
  rw [← prod_erase_mul U (fun r => r) (hs hq), Nat.cast_mul]
  convert dvd_mul_of_dvd_left (hj q hq) (↑(∏ r ∈ U.erase q, r) : ℤ) using 1
  ring

/-- A collision of the two short sums forces a prime divisor of a fixed integer. -/
private theorem collision_dvd {U S T : Finset ℕ} {p : ℕ} {b : ℤ} {j : ℕ → ℤ}
    (hp : p.Prime) (hb : ¬ (p : ℤ) ∣ b)
    (hs : S ⊆ U) (ht : T ⊆ U)
    (hj : ∀ q ∈ U, (p : ℤ) ∣ b - j q * q)
    (he : ∑ q ∈ S, j q = ∑ q ∈ T, j q) :
    p ∣ ((num U S : ℤ) - num U T).natAbs := by
  have ha := num_congr hs (fun q hq => hj q (hs hq))
  have hd := num_congr ht (fun q hq => hj q (ht hq))
  rw [he] at ha
  have h := dvd_sub ha hd
  rw [sub_sub_sub_cancel_right, ← mul_sub] at h
  exact Int.natCast_dvd.mp (((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).resolve_left hb)

theorem few_collisions {S T R : Finset ℕ} {P k : ℕ}
    (hP : 1 < P) (hk : 2*k ≤ P)
    (hU : ∀ q ∈ S ∪ T, Nat.Prime q ∧ q ≤ P^2)
    (hs : #S = k) (ht : #T = k) (hne : S ≠ T)
    (hR : ∀ p ∈ R, Nat.Prime p ∧ P ≤ p ∧
      ∃ (b : ℤ) (j : ℕ → ℤ), ¬ (p : ℤ) ∣ b ∧
        (∀ q ∈ S ∪ T, (p : ℤ) ∣ b - j q * q) ∧ (∑ q ∈ S, j q = ∑ q ∈ T, j q)) :
    #R ≤ 4*k+1 := by
  let U := S ∪ T
  have hsu : S ⊆ U := subset_union_left
  have htu : T ⊆ U := subset_union_right
  let n := ((num U S : ℤ) - num U T).natAbs
  have hn : n ≠ 0 := by
    refine (Int.natAbs_pos.mpr (sub_ne_zero.mpr ?_)).ne'
    intro e
    exact hne (num_inj (fun q hq => (hU q hq).1) hsu htu (by exact_mod_cast e))
  have hsub : R ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hp', _, b, j, hb, hj, he⟩ := hR p hp
    exact Nat.mem_primeFactors.mpr ⟨hp', collision_dvd hp' hb hsu htu hj he, hn⟩
  have hc : #U ≤ 2*k := (card_union_le S T).trans (by omega)
  have hbound {V : Finset ℕ} (h : #V = k) := num_le hP (fun q hq => (hU q hq).2) hc h
  have hpow : P ^ #R ≤ P ^ (4*k+1) := by
    calc
      _ = ∏ _p ∈ R, P := by rw [prod_const]
      _ ≤ ∏ p ∈ R, p := prod_le_prod fun p hp => (hR p hp).2.1
      _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
        ((prod_dvd_prod_of_subset R n.primeFactors id hsub).trans n.prod_primeFactors_dvd)
      _ ≤ num U S + num U T := by simpa using Int.natAbs_sub_le (num U S) (num U T)
      _ ≤ k * P ^ (4*k) + k * P ^ (4*k) := Nat.add_le_add (hbound hs) (hbound ht)
      _ = 2*k * P ^ (4*k) := by ring
      _ ≤ P ^ (4*k+1) := by rw [pow_succ']; gcongr
  exact le_of_not_gt fun h => (Nat.pow_lt_pow_right hP h).not_ge hpow

end TruthMines.Results.PrimeProgressionUnion

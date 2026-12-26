module

public import TruthMines.Results.CyclicTripleBasis.Scale
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Clusters of primes

We only need many primes in some short relative interval in some common
residue class. Chebyshev's bound and a pigeonhole argument suffice.
-/

@[expose] public section

open Finset Real

namespace TruthMines.Results.CyclicTripleBasis

private lemma enough_primes (B : ℕ) :
    ∃ K : ℕ, 0 < K ∧ B * K < Nat.primeCounting (K * K) := by
  let a := 16 * (B + 1)
  have ha : 2 ≤ a := by unfold a; omega
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have ha1 : (1 : ℝ) < a := by linarith
  have ha0 : (0 : ℝ) < a := by linarith
  refine ⟨a ^ 2, by positivity, ?_⟩
  rw [← pow_add]
  norm_num
  have hb : (B : ℝ) * (a : ℝ) ^ 2 < (Nat.primeCounting (a ^ 4) : ℝ) := by
    apply lt_of_lt_of_le _ (Chebyshev.pi_ge _)
    push_cast
    rw [lt_div_iff₀ (log_pos (one_lt_pow₀ ha1 (by decide : (4 : ℕ) ≠ 0)))]
    have hl := log_le_sub_one_of_pos ha0
    have hu : log ((a : ℝ) ^ 4 + 1) ≤ 5 * a := by
      have h : (a : ℝ) ^ 4 + 1 ≤ (a : ℝ) ^ 5 := by
        rw [pow_succ (a : ℝ) 4]
        nlinarith [one_le_pow₀ ha1.le (n := 4)]
      have := log_le_log (by positivity) h
      rw [log_pow] at this
      norm_num at this
      linarith
    have hbig : 16 * ((B : ℝ) + 1) = a := by unfold a; push_cast; rfl
    have hq : (4 * (B : ℝ) + 6) * (a : ℝ) ^ 3 ≤ (a : ℝ) ^ 4 * log 2 := by
      rw [pow_succ (a : ℝ) 3, mul_assoc]
      have h : 4 * (B : ℝ) + 6 ≤ a * log 2 := by
        nlinarith [Real.log_two_gt_d9]
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left h (by positivity))
    rw [log_pow]
    norm_num
    have ht : (a : ℝ) ≤ (a : ℝ) ^ 3 := by
      simpa using pow_le_pow_right₀ ha1.le (by decide : 1 ≤ (3 : ℕ))
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (B : ℝ) * a ^ 2 by positivity)]
  exact_mod_cast hb

private lemma prime_cluster (A D t : ℕ) (hD : 0 < D) :
    ∃ (K : ℕ) (s : Finset ℕ), 0 < K ∧ t < s.card ∧
      (∀ p ∈ s, Nat.Prime p ∧ A * K ≤ p) ∧
      ∀ p ∈ s, ∀ q ∈ s, |(q : ℤ) - p| < K ∧ (D : ℤ) ∣ (q : ℤ) - p := by
  obtain ⟨K, hK, h⟩ := enough_primes (A + 2 * D * t)
  let s := (K * K).primesLE \ range (A * K)
  let f (n : ℕ) := (n / K, n % D)
  have hs (p : ℕ) (hp : p ∈ s) : (p ≤ K * K ∧ Nat.Prime p) ∧ A * K ≤ p := by
    simpa [s, Nat.mem_primesLE] using hp
  have hf (p : ℕ) (hp : p ∈ s) : f p ∈ range (K + 1) ×ˢ range D := by
    have H := Nat.div_le_div_right (hs p hp).1.1 (c := K)
    rw [Nat.mul_div_cancel _ hK] at H
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le H),
      mem_range.mpr (Nat.mod_lt p hD)⟩
  have hcard : (range (K + 1) ×ˢ range D).card * t < s.card := by
    rw [card_product, card_range, card_range]
    have h' : (K * K).primesLE.card ≤ s.card + (range (A * K)).card :=
      card_le_card_sdiff_add_card
    rw [Nat.primesLE_card_eq_primeCounting, card_range] at h'
    change _ ≤ s.card + _ at h'
    nlinarith [Nat.mul_le_mul_right (D * t) (show K + 1 ≤ 2 * K by omega)]
  obtain ⟨v, _, hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hcard
  refine ⟨K, _, hK, hv, ?_, ?_⟩
  · intro p hp
    have H := hs p (mem_filter.mp hp).1
    exact ⟨H.1.2, H.2⟩
  · intro p hp q hq
    have he := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    obtain ⟨hd, hr⟩ := Prod.mk.inj he
    refine ⟨?_, Nat.modEq_iff_dvd.mp hr⟩
    have u := Nat.mod_add_div p K
    have w := Nat.mod_add_div q K
    rw [hd] at u
    rw [abs_lt]
    have := Nat.mod_lt p hK
    have := Nat.mod_lt q hK
    omega

/-- Distinct primes for any prescribed finite family of rows. -/
theorem exists_scale (ι : Type) [Fintype ι] (C R : ℕ) (hC : 0 < C) :
    ∃ (s : Scale C R) (p : ι ↪ ℕ), ∀ j, s.PrimeRow (p j) := by
  classical
  let A := R + C + C.factorial + 1
  obtain ⟨K, S, hK, hS, h, hh⟩ := prime_cluster A C.factorial
    (Fintype.card ι) (Nat.factorial_pos _)
  obtain ⟨P, hp⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hS)
  have ha : A * K = R * K + C * K + C.factorial * K + K := by unfold A; ring
  have hb : C.factorial ≤ C.factorial * K := Nat.le_mul_of_pos_right _ hK
  have hu (q : ℕ) (hq : q ∈ S) : C.factorial < q := by
    have := (h q hq).2
    omega
  have hp' := (h P hp).2
  have hc : Nat.Coprime C.factorial P := by
    apply Nat.Coprime.symm
    apply (h P hp).1.coprime_iff_not_dvd.mpr
    exact fun hd => (hu P hp).not_ge (Nat.le_of_dvd (Nat.factorial_pos _) hd)
  let s : Scale C R :=
    ⟨P - C * K, P, K, hK, by omega, hC, by omega, by omega, hc⟩
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card S by simpa using hS.le)
  exact ⟨s, g.trans (Function.Embedding.subtype _), fun i =>
    ⟨(h _ (g i).2).1, hu _ (g i).2, hh P hp _ (g i).2⟩⟩

end TruthMines.Results.CyclicTripleBasis

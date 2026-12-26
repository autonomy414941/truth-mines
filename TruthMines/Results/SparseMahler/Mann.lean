module

public import TruthMines.Results.SparseMahler.PrimeRotation

/-!
# Mann's theorem in the form needed for sparse polynomials

An integral relation amongst at most k roots of unity holds separately
on each fiber of the power map with exponent k factorial. Compare
H. B. Mann, *On linear relations between roots of unity* (1965),
Theorem 1. We need only the weaker factorial multiple of the primorial.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Finset
open scoped Classical

def period (k : ℕ) := ∏ l ∈ Icc 1 k, l

lemma period_pos (k : ℕ) : 0 < period k :=
  prod_pos fun _ h ↦ (mem_Icc.mp h).1

private lemma prime_step {n k : ℕ} (hn : 0 < n) (h : ¬ n ∣ period k) :
    ∃ p q : ℕ, p.Prime ∧ 0 < q ∧ n = p*q ∧ (p ∣ q ∨ k < p) := by
  by_cases hs : Squarefree n
  · have hex : ∃ p ∈ n.primeFactors, k < p := by
      by_contra! hle
      have hinc : n.primeFactors ⊆ Icc 1 k := fun p hp ↦
        mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos, hle p hp⟩
      have hd := prod_dvd_prod_of_subset _ _ (fun p ↦ p) hinc
      rw [Nat.prod_primeFactors_of_squarefree hs] at hd
      exact h hd
    obtain ⟨p,hp,hk⟩ := hex
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨q,rfl⟩ := Nat.dvd_of_mem_primeFactors hp
    exact ⟨p,q,hpp,Nat.pos_of_mul_pos_left hn,rfl,.inr hk⟩
  · rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,q,rfl⟩ := hs
    rw [mul_assoc] at hn ⊢
    exact ⟨p,p*q,hp,Nat.pos_of_mul_pos_left hn,rfl,.inl (dvd_mul_right _ _)⟩

variable {ι : Type*} {s : Finset ι} {e : ι → ℕ} {a : ι → ℤ}
    {n k : ℕ} {z : ℂ}

private lemma split_test (hk : #s ≤ k) (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (h : ∑ i ∈ s, (a i : ℂ) * z ^ e i = 0) (f : ℂ → ℂ) :
    ∑ i ∈ s, (a i : ℂ) * z ^ e i * f ((z ^ e i) ^ period k) = 0 := by
  induction n using Nat.strong_induction_on generalizing s e z f with
  | h n ih =>
    by_cases hd : n ∣ period k
    · have he (i : ι) : (z ^ e i) ^ period k = 1 := by
        rw [pow_right_comm, (hz.pow_eq_one_iff_dvd _).mpr hd, one_pow]
      simp only [he, ← sum_mul, h, zero_mul]
    obtain ⟨p,q,hp,hq,rfl,hb⟩ := prime_step hn hd
    have hpr : #s < p ∨ p ∣ q := hb.symm.imp_left fun h ↦ lt_of_le_of_lt hk h
    have hmap (i : ι) (_ : i ∈ s) : e i % p ∈ range p := mem_range.mpr (Nat.mod_lt _ hp.pos)
    rw [← sum_fiberwise_of_maps_to hmap]
    refine sum_eq_zero fun r hr ↦ ?_
    let u := s.filter (fun i ↦ e i % p = r)
    have he (i : ι) (hi : i ∈ u) : z ^ e i = z ^ r * (z ^ p) ^ (e i / p) := by
      rw [← pow_mul, ← pow_add, ← (mem_filter.mp hi).2, Nat.mod_add_div]
    have h0 := prime_split hp hq hz hpr.symm h (mem_range.mp hr)
    have h1 : ∑ i ∈ u, (a i : ℂ) * (z ^ p) ^ (e i / p) = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero r (hz.ne_zero hn.ne'))
      rw [mul_zero, mul_sum, ← h0]
      exact sum_congr rfl fun i hi ↦ by rw [he i hi, mul_left_comm]
    have h2 := ih q (lt_mul_of_one_lt_left hq hp.one_lt)
      ((card_filter_le _ _).trans hk) hq (hz.pow hn rfl) h1
      (fun w ↦ f ((z ^ r) ^ period k * w))
    rw [← mul_zero (z ^ r), ← h2, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [he i hi, mul_pow]
    ac_rfl

theorem mann (hk : #s ≤ k) (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (h : ∑ i ∈ s, (a i : ℂ) * z ^ e i = 0) (v : ℂ) :
    ∑ i ∈ s with (z ^ e i) ^ period k = v, (a i : ℂ) * z ^ e i = 0 := by
  simpa only [mul_ite, mul_one, mul_zero, sum_filter] using
    split_test hk hn hz h (fun y ↦ if y = v then 1 else 0)

end TruthMines.Results.SparseMahler

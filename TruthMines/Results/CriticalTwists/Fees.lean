module

public import TruthMines.Results.CriticalTwists.Loss

@[expose] public noncomputable section

namespace TruthMines.Results.CriticalTwists

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # A strict numerical margin from odd divisors -/

private def lastOdd (n : ℕ) : ℕ := if Odd n then n else n-1

private theorem neighbors {n : ℕ} (hn : 9 ≤ n) :
    fee (n+1) / ((n+1:ℕ):ℝ) ≤ (1/2) * (1/(lastOdd n:ℝ) - 1/(lastOdd (n+1):ℝ)) := by
  have hn' : (9:ℝ) ≤ n := by exact_mod_cast hn
  by_cases h : Odd (n+1)
  · have h' : ¬Odd n := by rw [Nat.odd_iff] at h ⊢; omega
    rw [fee,ite_eq_left (by exact ⟨h,by omega,by omega⟩),lastOdd,lastOdd,ite_eq_left h,
      ite_eq_right h',Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    have hp : 0 < (n:ℝ)-1 := by linarith
    have hq : 0 < (n:ℝ) := by linarith
    rw [add_sub_cancel_right]
    field_simp
    linarith
  have h' : Odd n := by rw [Nat.odd_iff] at h ⊢; omega
  simp [fee,h,lastOdd,h']

private theorem base_fees :
    ∑ k ∈ Icc 1 9, fee k / k ≤ 3/10 - 1/2/(lastOdd 9:ℝ) := by
  norm_num [show Icc 1 (9:ℕ) = {1,2,3,4,5,6,7,8,9} by decide,fee,lastOdd,Nat.odd_iff]

private theorem fee_sum (n : ℕ) :
    ∑ k ∈ Icc 1 n, fee k / k ≤ 3/10 := by
  have he (m : ℕ) (hm : 9 ≤ m) :
      ∑ k ∈ Icc 1 m, fee k / k ≤ 3/10 - 1/2/(lastOdd m:ℝ) := by
    induction m, hm using Nat.le_induction with
    | base => exact base_fees
    | succ m hm ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ m+1)]
      have h := neighbors hm
      simp only [mul_sub,← mul_div_assoc,mul_one] at h
      linarith
  refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (le_max_left n 9))
    (fun k _ _ => div_nonneg (fee_nonneg k) (by positivity))).trans ?_
  exact (he _ (le_max_right n 9)).trans (sub_le_self _ (by positivity))

private theorem extra (n : ℕ) :
    (∑ k ∈ Icc 1 n, (if 10000 < k then fee k else 0) / k) ≤
      1/10000 - 1/((max n 10000:ℕ):ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    by_cases h : 10000 < n+1
    · rw [ite_eq_left h,max_eq_left h.le]
      rw [max_eq_left (by omega : 10000 ≤ n)] at ih
      have hl : (10000:ℝ) ≤ n := by exact_mod_cast (show 10000 ≤ n by omega)
      have hn : (0:ℝ) < n := by linarith
      have hu : fee (n+1) ≤ (n:ℝ)⁻¹ := by
        unfold fee
        split
        · simp
        positivity
      have hv : (n:ℝ)⁻¹ / ((n+1:ℕ):ℝ) = 1/n - (1:ℝ)/((n+1:ℕ):ℝ) := by
        push_cast
        field_simp
        ring
      exact (add_le_add ih (div_le_div_of_nonneg_right hu (by positivity))).trans
        (by rw [hv]; linarith)
    rw [ite_eq_right h,zero_div,add_zero,max_eq_right (by omega : n+1 ≤ 10000)]
    rwa [max_eq_right (by omega : n ≤ 10000)] at ih

theorem cost_sum (n : ℕ) : (∑ k ∈ Icc 1 n, cost k / k) ≤ 301/1000 := by
  simp only [cost,add_div,sum_add_distrib]
  exact (add_le_add (fee_sum n) (extra n)).trans (by
    linarith [show (0:ℝ) ≤ 1/((max n 10000:ℕ):ℝ) by positivity])

theorem cost_crude (n : ℕ) :
    ∑ k ∈ Icc 1 n, cost k ≤ 20000 + (n:ℝ)/5000 := by
  rw [← sum_filter_add_sum_filter_not _ (fun k => k ≤ 10000)]
  refine add_le_add ?_ ?_
  · have hc : ((Icc 1 n).filter (fun k => k ≤ 10000)).card ≤ 10000 := by
      refine (card_le_card (show _ ⊆ Icc 1 10000 from fun k hk =>
        mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hk).1).1,(mem_filter.mp hk).2⟩)).trans ?_
      rw [Nat.card_Icc]
    refine (sum_le_card_nsmul _ cost 2 ?_).trans ?_
    · intro k _
      have h : fee k ≤ 1 := by
        unfold fee
        split
        next h =>
          have : (3:ℝ) ≤ k := by exact_mod_cast h.2.1
          exact inv_le_one_of_one_le₀ (by linarith)
        norm_num
      unfold cost
      split <;> linarith
    rw [nsmul_eq_mul]
    linarith [show (↑((Icc 1 n).filter (fun k => k ≤ 10000)).card:ℝ) ≤ 10000 by
      exact_mod_cast hc]
  have hc : ((Icc 1 n).filter (fun k => ¬ k ≤ 10000)).card ≤ n :=
    (card_filter_le _ _).trans (by simp [Nat.card_Icc])
  refine (sum_le_card_nsmul _ cost (1/5000) ?_).trans ?_
  · intro k hk
    have ht : 10000 < k := lt_of_not_ge (mem_filter.mp hk).2
    have hs : (10001:ℝ) ≤ k := by exact_mod_cast ht
    have hu : fee k ≤ 1/10000 := by
      unfold fee
      split
      · rw [one_div]
        exact inv_anti₀ (by norm_num) (by linarith)
      norm_num
    rw [cost,ite_eq_left ht]
    linarith
  rw [nsmul_eq_mul,mul_one_div]
  gcongr

end TruthMines.Results.CriticalTwists

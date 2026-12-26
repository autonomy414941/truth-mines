module

public import TruthMines.Results.CriticalTwists.Weights

@[expose] public noncomputable section

namespace TruthMines.Results.CriticalTwists

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # The loss at the odd divisors

Using all odd integers except nine is already enough in the upper
bound for the loss. We charge a second copy for the omitted factors
of the bounded weight.
-/

open TwistDisks

def fee (k : ℕ) : ℝ :=
  if Odd k ∧ 3 ≤ k ∧ k ≠ 9 then (k-1:ℝ)⁻¹ else 0

def cost (k : ℕ) : ℝ := fee k + if 10000 < k then fee k else 0

theorem fee_nonneg (k : ℕ) : 0 ≤ fee k := by
  unfold fee
  split
  next h =>
    have hn : (3:ℝ) ≤ k := by exact_mod_cast h.2.1
    exact inv_nonneg.mpr (by linarith)
  exact le_rfl

theorem cost_nonneg (k : ℕ) : 0 ≤ cost k := by
  unfold cost
  have := fee_nonneg k
  split <;> linarith

private theorem fee_eval {r p : ℕ} (hp : p ∈ oddPrimes r) : fee p = ((p:ℝ)-1)⁻¹ := by
  obtain ⟨hp,hq,-,ho⟩ := mem_odd hp
  have h : p ≠ 9 := by
    rintro rfl
    exact (by decide : ¬Nat.Prime 9) hq
  exact ite_eq_left (show Odd p ∧ 3 ≤ p ∧ p ≠ 9 from ⟨ho,hp,h⟩)

private theorem charge_prime {p r : ℕ} (hp : p ∈ oddPrimes r) :
    wt r * (r/p).totient ≤ share r * fee p := by
  obtain ⟨hlt,hp',hd,-⟩ := mem_odd hp
  have h : (p-1) * (r/p).totient ≤ r.totient := by
    have he := Nat.mul_div_cancel' hd
    conv_rhs => rw [← he]
    by_cases h : p ∣ r/p
    · rw [Nat.totient_mul_of_prime_of_dvd hp' h]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    rw [Nat.totient_mul_of_prime_of_not_dvd hp' h]
  have h' : ((p:ℝ)-1) * ((r/p).totient:ℝ) ≤ (r.totient:ℝ) := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr h
    rwa [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at hh
  have hp₀ : (2:ℝ) < p := by exact_mod_cast hlt
  rw [fee_eval hp,← div_eq_mul_inv,le_div_iff₀ (by linarith),mul_assoc,mul_comm _ ((p:ℝ)-1)]
  exact (mul_le_mul_of_nonneg_left h' (wt_pos _).le).trans (wt_upper r)

theorem cost_bound {r : ℕ} (hr : 0 < r) :
    share r ≤ wt r * ((level (modulus r)).card:ℝ) +
       ∑ k ∈ r.divisors, share r * cost k := by
  have h : (r.totient:ℝ) ≤ ((level (modulus r)).card:ℝ) +
      ∑ p ∈ oddPrimes r, ((r/p).totient:ℝ) := by exact_mod_cast primitive_loss hr
  have hu := mul_le_mul_of_nonneg_left h (wt_pos r).le
  rw [mul_add,mul_sum] at hu
  have hv := sum_le_sum (s := oddPrimes r) (fun _ hp => charge_prime hp)
  have he : share r * (∑ p ∈ rest r, (p:ℝ)⁻¹) ≤
      ∑ p ∈ oddPrimes r, share r * (if 10000 < p then fee p else 0) := by
    simp only [mul_ite,mul_zero,← sum_filter,rest,not_le,mul_sum]
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (share_range r).1
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    rw [fee_eval h₁]
    have h₃ : (10000:ℝ) < p := by exact_mod_cast h₂
    exact inv_anti₀ (by linarith) (by linarith)
  refine le_trans ?_ (add_le_add_right (sum_le_sum_of_subset_of_nonneg
    (show oddPrimes r ⊆ r.divisors from fun _ hp =>
      Nat.mem_divisors.mpr ⟨(mem_odd hp).2.2.1,hr.ne'⟩)
    (fun _ _ _ => mul_nonneg (share_range r).1 (cost_nonneg _))) _)
  simp only [cost,mul_add,sum_add_distrib]
  linarith [wt_lower r]

end TruthMines.Results.CriticalTwists

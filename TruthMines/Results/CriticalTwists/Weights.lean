module

public import TruthMines.Results.CriticalTwists.Conductor

@[expose] public noncomputable section

namespace TruthMines.Results.CriticalTwists

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Bounded weights approaching the arithmetic large sieve weights -/

open TwistDisks

def share (r : ℕ) : ℝ := if 2 ∣ r then (r:ℝ)/2 else r

theorem share_range (r : ℕ) : 0 ≤ share r ∧ share r ≤ r := by
  unfold share
  split <;> constructor <;> first | positivity | linarith [Nat.cast_nonneg (α := ℝ) r]

def tiny (r : ℕ) := (oddPrimes r).filter (fun p => p ≤ 10000)

def rest (r : ℕ) := (oddPrimes r).filter (fun p => ¬ p ≤ 10000)

def wt (r : ℕ) : ℝ := ∏ p ∈ tiny r, (1 - (p:ℝ)⁻¹)⁻¹

private theorem range_factor {r p : ℕ} (hp : p ∈ oddPrimes r) :
    1/2 ≤ 1-(p:ℝ)⁻¹ ∧ 1-(p:ℝ)⁻¹ ≤ 1 := by
  have h : (2:ℝ) < p := by exact_mod_cast (mem_odd hp).1
  constructor
  · linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h.le,
      show (p:ℝ)⁻¹ = 1/p by rw [one_div]]
  linarith [inv_nonneg.mpr (by positivity : 0 ≤ (p:ℝ))]

theorem wt_pos (r : ℕ) : 0 < wt r := by
  refine prod_pos fun p hp => inv_pos.mpr ?_
  exact lt_of_lt_of_le (by norm_num) (range_factor (mem_filter.mp hp).1).1

theorem wt_bounded : ∃ K : ℝ, 0 < K ∧ ∀ r, wt r ≤ K := by
  refine ⟨(2:ℝ)^(10001:ℕ),by positivity,fun r => ?_⟩
  have hc : (tiny r).card ≤ 10001 :=
    (card_le_card (show tiny r ⊆ range 10001 from
      fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2))).trans
        (by rw [card_range])
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc)
  rw [← prod_const]
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    have := (range_factor (mem_filter.mp hp).1).1
    exact inv_nonneg.mpr (by linarith)
  intro p hp
  simpa using inv_anti₀ (by norm_num : (0:ℝ) < 1/2) (range_factor (mem_filter.mp hp).1).1

private theorem totient_odd (r : ℕ) :
    (r.totient:ℝ) = share r * ∏ p ∈ oddPrimes r, (1-(p:ℝ)⁻¹) := by
  rcases eq_or_ne r 0 with rfl|hr
  · simp [share]
  have h := congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors r)
  push_cast at h
  rw [h,share,oddPrimes]
  split
  next he =>
    have ht := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,hr⟩
    rw [← mul_prod_erase r.primeFactors (fun p => 1-(p:ℝ)⁻¹) ht]
    push_cast
    ring
  next he =>
    rw [erase_eq_of_notMem (fun h => he (Nat.dvd_of_mem_primeFactors h))]

theorem wt_total (r : ℕ) :
    wt r * r.totient = share r * ∏ p ∈ rest r, (1-(p:ℝ)⁻¹) := by
  rw [totient_odd,← prod_filter_mul_prod_filter_not (oddPrimes r) (fun p => p ≤ 10000)]
  have hi : wt r * ∏ p ∈ tiny r, (1-(p:ℝ)⁻¹) = 1 := by
    unfold wt
    rw [← prod_mul_distrib]
    refine prod_eq_one fun p hp => inv_mul_cancel₀ (ne_of_gt ?_)
    exact lt_of_lt_of_le (by norm_num) (range_factor (mem_filter.mp hp).1).1
  change wt r * (share r * ((∏ p ∈ tiny r, (1-(p:ℝ)⁻¹)) * _)) = _
  unfold rest
  linear_combination (share r * ∏ p ∈ (oddPrimes r).filter (fun p => ¬ p ≤ 10000),
    (1-(p:ℝ)⁻¹)) * hi

theorem wt_upper (r : ℕ) : wt r * r.totient ≤ share r := by
  rw [wt_total]
  apply mul_le_of_le_one_right (share_range r).1
  refine prod_le_one₀ ?_ (fun p hp => (range_factor (mem_filter.mp hp).1).2)
  exact fun p hp => le_trans (by norm_num) (range_factor (mem_filter.mp hp).1).1

theorem wt_lower (r : ℕ) :
    share r - share r * ∑ p ∈ rest r, (p:ℝ)⁻¹ ≤ wt r * r.totient := by
  have lower (S : Finset ℕ) (hs : S ⊆ oddPrimes r) :
      1 - ∑ p ∈ S, (p:ℝ)⁻¹ ≤ ∏ p ∈ S, (1-(p:ℝ)⁻¹) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [sum_insert hp,prod_insert hp]
      have hv := (range_factor (hs (mem_insert_self _ _))).1
      have hc := mul_le_mul_of_nonneg_left (ih (fun _ h => hs (mem_insert_of_mem h)))
        (show 0 ≤ 1-(p:ℝ)⁻¹ by linarith)
      linarith [show 0 ≤ (p:ℝ)⁻¹ * ∑ q ∈ S, (q:ℝ)⁻¹ by positivity]
  rw [wt_total]
  simpa only [mul_sub,mul_one] using mul_le_mul_of_nonneg_left
    (lower (rest r) (filter_subset _ _)) (share_range r).1

theorem weight_level (r : ℕ) : wt r * ((level (modulus r)).card:ℝ) ≤ r := by
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (level_le r)) (wt_pos r).le).trans
    ((wt_upper r).trans (share_range r).2)

end TruthMines.Results.CriticalTwists

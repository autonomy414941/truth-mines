import Mathlib.Analysis.PSeries
import TruthMines.PolynomialPowerFree.Tails

/-!
# A moment estimate

Ordering the weights by size costs a convergent p-series after
raising them to any power p above one. The second use of the same
series sums the powers m^l dividing the excess of a fixed value.
-/

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.AbcCounting

noncomputable section

namespace PolynomialPowerFree

private lemma ordered {α : Type*} (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    {p K : ℝ} (hp : 1 < p) (hk : 0 ≤ K) (s : Finset α)
    (h : ∀ t ⊆ s, ∀ Y : ℝ, 0 < Y → (∀ i ∈ t, Y ≤ w i) → (#t : ℝ) * Y ≤ K) :
    ∑ i ∈ s, (w i)^p ≤ ∑ j ∈ range #s, (K / ((j+1 : ℕ) : ℝ))^p := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image w h0
    have hc := card_pos.mpr h0
    have hn : #(s.erase i) + 1 = #s := by rw [card_erase_of_mem hi]; omega
    have hu : w i ≤ K / (#s : ℝ) := by
      rcases (hw i).eq_or_lt with he | he
      · rw [← he]; positivity
      rw [le_div_iff₀ (Nat.cast_pos.mpr hc), mul_comm]
      exact h s Subset.rfl _ he hmin
    have ht := ih (s.erase i) (erase_ssubset hi) (fun _ ht => h _ (ht.trans (erase_subset ..)))
    rw [← sum_erase_add _ _ hi, ← hn, sum_range_succ, hn]
    exact add_le_add ht (rpow_le_rpow (hw i) hu (by linarith))

def series (p : ℝ) := ∑' j : ℕ, (j : ℝ)^(-p)

lemma series_pos {p : ℝ} (hp : 1 < p) : 0 < series p :=
  (summable_nat_rpow.mpr (show -p < -1 by linarith)).tsum_pos
    (fun j => by positivity) 1 (by simp)

theorem moment_of_distribution {α : Type*} (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    {p K : ℝ} (hp : 1 < p) (hk : 0 ≤ K) (s : Finset α)
    (h : ∀ t ⊆ s, ∀ Y : ℝ, 0 < Y → (∀ i ∈ t, Y ≤ w i) → (#t : ℝ) * Y ≤ K) :
    ∑ i ∈ s, w i ^ p ≤ K ^ p * series p := by
  refine (ordered w hw hp hk s h).trans ?_
  have hsum : Summable (fun j : ℕ => (j : ℝ)^(-p)) := summable_nat_rpow.mpr (by linarith)
  calc
    _ = K ^ p * ∑ j ∈ (range #s).image Nat.succ, (j : ℝ)^(-p) := by
      rw [sum_image Nat.succ_injective.injOn, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [div_rpow hk (Nat.cast_nonneg _), rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun i _ => by positivity))
      (by positivity)

/-- Each quotient of the excess by m^l occurs at most once. -/
theorem power_sum {p : ℝ} (hp : 1 < p) {l y : ℕ} (hl : 0 < l) (hy : y ≠ 0)
    (s : Finset ℕ) (h : ∀ m ∈ s, m ^ (l+1) ∣ y) :
    ∑ m ∈ s, (m : ℝ)^l ≤ (excess y : ℝ)^p * series p := by
  let q (m : ℕ) := excess y / m^l
  have he (m : ℕ) (hm : m ∈ s) : q m * m^l = excess y :=
    Nat.div_mul_cancel (power_dvd_excess (h m hm))
  have hn := excess_pos hy
  have hq (m : ℕ) (hm : m ∈ s) : 0 < q m ∧ 0 < m^l :=
    by
      have hpos : 0 < q m * m^l := by rw [he m hm]; exact hn
      exact ⟨Nat.pos_of_mul_pos_right hpos, Nat.pos_of_mul_pos_left hpos⟩
  have hi : Set.InjOn q ↑s := by
    intro i hi j hj hij
    apply Nat.pow_left_injective hl.ne'
    apply Nat.eq_of_mul_eq_mul_left (hq i hi).1
    rw [he i hi, hij, he j hj]
  have hsum : Summable (fun j : ℕ => (j : ℝ)^(-p)) := summable_nat_rpow.mpr (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum (s.image q) (fun i _ => by positivity))
    (show 0 ≤ (excess y : ℝ)^p by positivity))
  rw [sum_image hi, mul_sum]
  apply sum_le_sum
  intro m hm
  have hm1 : 1 ≤ (m : ℝ)^l := by exact_mod_cast (hq m hm).2
  have hq1 : 0 < (q m : ℝ) := Nat.cast_pos.mpr (hq m hm).1
  apply (self_le_rpow_of_one_le hm1 hp.le).trans
  rw [rpow_neg hq1.le, ← div_eq_mul_inv, ← div_rpow (by positivity) hq1.le]
  have hh : (excess y : ℝ) / q m = (m : ℝ)^l := by
    rw [div_eq_iff hq1.ne', mul_comm]
    exact_mod_cast (he m hm).symm
  rw [hh]

end PolynomialPowerFree

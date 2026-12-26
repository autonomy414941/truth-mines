module

public import TruthMines.Results.BernoulliEndpoint.Band

/-!
# A dimension-free bound for the weighted phase error
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

lemma crosses {b : ℝ} (hb : 0 < b) : ∃ j, 16 < (base j : ℝ)^8*b := by
  obtain ⟨j,hj⟩ := exists_nat_gt (16/b)
  have hc : j ≤ base j := Nat.lt_two_pow_self.le.trans
    (Nat.lt_two_pow_self (n := 2^j)).le
  have he : (j:ℝ) ≤ (base j : ℝ)^8 := by
    exact_mod_cast hc.trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)
  exact ⟨j,(div_lt_iff₀ hb).mp (hj.trans_le he)⟩

def tier (b : ℝ) (hb : 0 < b) := Nat.find (crosses hb)

lemma tier_zero {b : ℝ} {hb : 0 < b} (h : tier b hb = 0) : 1/16 < b := by
  have hh : 16 < (base (tier b hb) : ℝ)^8*b := Nat.find_spec (crosses hb)
  rw [h, base_zero] at hh
  norm_num at hh
  linarith

lemma tier_succ {b : ℝ} {hb : 0 < b} {j : ℕ} (h : tier b hb = j+1) :
    (base j : ℝ)^8*b ≤ 16 ∧ 16 ≤ (base j : ℝ)^16*b := by
  have hh : 16 < (base (tier b hb) : ℝ)^8*b := Nat.find_spec (crosses hb)
  have hj : j < tier b hb := h.symm ▸ Nat.lt_succ_self j
  rw [h, base_next, Nat.cast_pow, ← pow_mul] at hh
  exact ⟨not_lt.mp (Nat.find_min (crosses hb) hj), hh.le⟩

variable {G ι : Type} [AddCommGroup G] [Fintype G]

def budget (p : Law G) : ℕ → ℝ
  | 0 => 0
  | j+1 => ∑ r ∈ range 17, payment p j r

lemma budget_sum (p : Law G) (n : ℕ) :
    ∑ j ∈ range (n+1), budget p j ≤ 255 * gap p := by
  rw [sum_range_succ']
  simp only [budget, add_zero, payment]
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ range 17, 5 * (3 * gap p)) ?_ ?_
  · apply sum_le_sum
    intro r _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (noise_total p r n) (by norm_num)
  · simp
    linarith

lemma tier_price (p : Law G) (χ : ι → AddChar G ℂ) (b : ι → ℝ)
    (s : Finset ι) (hb : ∀ i, 0 < b i) (he : ∀ i, energy p (χ i) ≤ b i)
    (j : ℕ) (hj : ∀ i ∈ s, tier (b i) (hb i) = j) :
    Price p (fun x ↦ ∑ i ∈ s, loss (χ i) (b i) x)
      (budget p j + 16 * ∑ i ∈ s, b i) := by
  cases j with
  | zero =>
    rw [budget, zero_add]
    refine ⟨G,Law.unit,fun _ _ ↦ 16 * ∑ i ∈ s, b i,?_,by simp⟩
    intro _ x y
    rw [← add_mul, mul_sum]
    apply sum_le_sum
    intro i hi
    have hu := tier_zero (hj i hi)
    rw [loss, div_le_iff₀ (mul_pos (by norm_num) (hb i))]
    nlinarith [err_nn (χ i) (x-y), err_le (χ i) (x-y)]
  | succ k =>
    exact band p χ b s k (fun i _ ↦ hb i) (fun i _ ↦ he i)
      (fun i hi ↦ (tier_succ (hj i hi)).1) (fun i hi ↦ (tier_succ (hj i hi)).2)

/-- The aggregate price has no term involving the number of scales. -/
lemma total_price (p : Law G) (χ : ι → AddChar G ℂ) (b : ι → ℝ) (s : Finset ι)
    (hb : ∀ i, 0 < b i) (he : ∀ i, energy p (χ i) ≤ b i) :
    Price p (fun x ↦ ∑ i ∈ s, loss (χ i) (b i) x)
      (255 * gap p + 16 * ∑ i ∈ s, b i) := by
  let t i := tier (b i) (hb i)
  obtain ⟨n,hn⟩ := exists_nat_subset_range (s.image t)
  have ht (i) (hi : i ∈ s) : t i ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (hn (mem_image_of_mem t hi))))
  have h := Price.sum (p := p) (range (n+1)) _ _ (fun j _ ↦
    tier_price p χ b (s.filter fun i ↦ t i = j) hb he j
      (fun _ hi ↦ (mem_filter.mp hi).2))
  apply h.mono
  · intro x
    exact (sum_fiberwise_of_maps_to ht (fun i ↦ loss (χ i) (b i) x)).symm.le
  · rw [sum_add_distrib, ← mul_sum, sum_fiberwise_of_maps_to ht]
    exact add_le_add (budget_sum p n) le_rfl

lemma partition_lower (p : Law G) (χ : ι → AddChar G ℂ) (b : ι → ℝ) (s : Finset ι)
    (hb : ∀ i, 0 < b i) (he : ∀ i, energy p (χ i) ≤ b i) :
    log (Fintype.card G) - log (∑ x, exp (-(∑ i ∈ s, loss (χ i) (b i) x))) ≤
      512 * gap p + 32 * ∑ i ∈ s, b i := by
  exact (total_price p χ b s hb he).partition.trans_eq (by ring)

end TruthMines.Results.BernoulliEndpoint

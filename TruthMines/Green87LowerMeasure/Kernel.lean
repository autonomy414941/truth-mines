module

public import TruthMines.Green87LowerMeasure.Layers

/-! A nonnegative trigonometric test on any short frequency set. -/

@[expose] public section

noncomputable section
namespace Green87
open Finset Real

private lemma small_arc {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : 1 - 1 / (2:ℝ)^(370*n) ≤ x) (hx' : x ≤ 1) :
    |log x| ≤ 2 / (2:ℝ)^(370*n) := by
  let d := (2:ℝ)^(370*n)
  have hd : 2 ≤ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ 370*n by omega)
  change 1 - 1/d ≤ x at hx
  have hh : 1/2 ≤ x := by linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hd]
  have hp : 0 < x := by linarith
  rw [abs_of_nonpos (by linarith [log_le_sub_one_of_pos hp] : log x ≤ 0)]
  have he : x⁻¹ - 1 ≤ 2 / d := by
    rw [← one_div, sub_le_iff_le_add, div_le_iff₀ hp]
    rw [add_mul, one_mul]
    have he := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2/d)
    rw [show (2/d)*(1/2) = 1/d by ring] at he
    linarith
  change -log x ≤ 2 / d
  linarith [one_sub_inv_le_log_of_pos hp]

private lemma cos_large {n : ℕ} (hn : 1 ≤ n) {k : ℤ}
    (hk : |(k:ℝ)| * 32 ≤ (2:ℝ)^(370*n)) {x : ℝ}
    (hx : 1 - 1 / (2:ℝ)^(370*n) ≤ x) (hx' : x ≤ 1) :
    1/2 ≤ cos (phase k x) := by
  rw [← Real.cos_pi_div_three, ← Real.cos_abs (phase k x)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
  unfold phase
  rw [abs_mul, abs_mul, abs_of_pos two_pi_pos, abs_div, abs_of_pos log2pos]
  have hl := log2pos
  calc
    _ ≤ (2:ℝ)^(370*n) / 32 * (2 * π * (2 / 2^(370*n) / log 2)) := by
      exact mul_le_mul ((le_div_iff₀ (by norm_num)).mpr hk)
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (small_arc hn hx hx') hl.le)
          two_pi_pos.le) (by positivity) (by positivity)
    _ ≤ π/3 := by
      field_simp
      linarith [log_two_gt_d9]

/-- Every pairwise frequency difference fits in the indicated window. -/
def Narrow (n : ℕ) (s : Finset ℤ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, |((i-j:ℤ):ℝ)| * 32 ≤ (2:ℝ)^(370*n)

private lemma kernel_nonneg (s : Finset ℤ) (x : ℝ) :
    0 ≤ ∑ z ∈ s ×ˢ s, cos (phase (z.1-z.2) x) := by
  have hp (i j : ℤ) : phase (i-j) x = phase i x - phase j x := by
    simp [phase, sub_mul]
  rw [sum_product]
  simp only [hp, cos_sub, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma kernel_large {n : ℕ} (hn : 1 ≤ n) {s : Finset ℤ} (hs : Narrow n s)
    {x : ℝ} (hx : 1 - 1 / (2:ℝ)^(370*n) ≤ x) (hx' : x ≤ 1) :
    (s.card:ℝ)^2 / 2 ≤ ∑ z ∈ s ×ˢ s, cos (phase (z.1-z.2) x) := by
  calc
    _ = ∑ _z ∈ s ×ˢ s, (1/2:ℝ) := by
      rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro z hz
      obtain ⟨hi,hj⟩ := mem_product.mp hz
      exact cos_large hn (hs _ hi _ hj) hx hx'

lemma coeff_lower {n L : ℕ} (hn : 1 ≤ n) (hL : 1060 + 1000*n ≤ L)
    {c : ℝ} (hc : c ≤ 1) {s : Finset ℤ} (hs : Narrow n s) (M : ℕ) :
    (s.card:ℝ)^2 / 2 * ((1/3 : ℝ)^1060 * ((1/2 : ℝ)^120)^n) ≤
      ∑ z ∈ s ×ˢ s, coeff c L M (z.1-z.2) := by
  unfold coeff
  rw [sum_comm]
  let g := fun z : ℤ × ℤ => wave c (z.1-z.2)
  have he (i : ℕ) (a : List ℤ) :
      ∑ z ∈ s ×ˢ s, g z i a =
      renew (i-a.length) * tau a ^ c * ∑ z ∈ s ×ˢ s, cos (phase (z.1-z.2) (tau a)) := by
    simp only [g, wave, Finset.mul_sum]
  have hpos (i : ℕ) (a : List ℤ) : 0 ≤ ∑ z ∈ s ×ˢ s, g z i a := by
    rw [he]
    exact mul_nonneg (wave_weight_nonneg ..) (kernel_nonneg ..)
  refine le_trans ?_ (single_le_sum (f := fun m : ℕ =>
    ∑ z ∈ s ×ˢ s, killed m (g z) L 0 (m == 0) []) ?_ (show 0 ∈ range (M+1) by simp))
  · refine (mul_le_mul_of_nonneg_left (lowerMeasure_concentration n L hn hL c hc)
      (by positivity : (0:ℝ) ≤ (s.card:ℝ)^2 / 2)).trans ?_
    apply killed_compare (s ×ˢ s) _ (payoff n c) g
    intro i a
    unfold payoff
    split
    · rename_i hx
      rw [he, mul_comm _ (renew _ * _)]
      exact mul_le_mul_of_nonneg_left (kernel_large hn hs hx (tau_le _)) (wave_weight_nonneg ..)
    · rw [mul_zero]
      exact hpos i a
  · intro m _
    simpa only [zero_mul] using killed_compare (s ×ˢ s) 0 (payoff n c) g
      (fun i a => by rw [zero_mul]; exact hpos i a) m L 0 (m == 0) []

end Green87

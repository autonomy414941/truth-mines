import TruthMines.ExponentialRank.Estimate

/-! Bounding the recursion by a weighted sum over subsets. One step costs
a factor of the extension-field size times a constant raised to the number
of slots. The constant depends only on a lower bound for the field size. -/

namespace TruthMines.ExponentialRank
open Finset
noncomputable section

structure Budget (q : ℕ) (c : ℝ) : Prop where
  one : 1 ≤ c
  weights : ∃ w d : ℝ, 0 ≤ w ∧ 1 ≤ d ∧ c ≤ w*d^q ∧ (w+1)*d ≤ c

variable {q : ℕ} {c : ℝ}

theorem Budget.make (h : 1 ≤ c) {w : ℝ} (hw : 0 < w) (hc : w+1 ≤ c)
    {m : ℕ} (hm : m ≤ q) (hb : c * (w+1)^m ≤ w * c^m) : Budget q c := by
  let d := c / (w+1)
  have he : 1 ≤ d := (one_le_div (by positivity)).mpr hc
  refine ⟨h, w, d, hw.le, he, ?_, ?_⟩
  · have hh : c ≤ w * d^m := by
      unfold d
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact hb
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he hm) hw.le)
  · unfold d
    rw [mul_div_cancel₀ _ (by positivity : w+1 ≠ 0)]

theorem budget_three (hq : 3 ≤ q) : Budget q 3 :=
  Budget.make (by norm_num) (w := 1) (by norm_num) (by norm_num) hq (by norm_num)

theorem budget_large (hq : 4096 ≤ q) : Budget q (401/400) := by
  refine Budget.make (by norm_num) (w := 1/4096) (by norm_num) (by norm_num) hq ?_
  have h₁ : (1/4096 + 1 : ℝ)^4096 ≤ 3 := by
    calc
      _ ≤ Real.exp (1/4096) ^ 4096 :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 := exp_one
  have h₂ : (16384 : ℝ) ≤ (401/400 : ℝ)^4095 := by
    calc
      _ = 2^14 := by norm_num
      _ ≤ ((401/400 : ℝ)^280)^14 := by
        apply pow_le_pow_left₀ (by norm_num)
        rw [show (280 : ℕ) = 70*4 from rfl, pow_mul]
        exact le_trans (by norm_num : (2 : ℝ) ≤ (119/100)^4)
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
  rw [show (4096 : ℕ) = 4095 + 1 from rfl, pow_succ (401/400 : ℝ)]
  refine le_trans (mul_le_mul_of_nonneg_left h₁ (by norm_num)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₂ (by norm_num : (0 : ℝ) ≤ 401/400)) (by norm_num))
  norm_num

theorem Budget.sum_bound (h : Budget q c) {S : Type} (s : Finset S)
    (a : Finset S → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ u, a u ≤ b * c ^ #u) (hz : ∀ u, #s < q * #u → a u = 0) :
    (∑ u ∈ s.powerset, a u) ≤ b * c ^ #s := by
  classical
  obtain ⟨w,d,hw,hd,hc,he⟩ := h.weights
  have h₀ : 0 ≤ c := le_trans zero_le_one h.one
  have hd' : 0 ≤ d := le_trans zero_le_one hd
  calc
    _ ≤ ∑ u ∈ s.powerset, b * (w ^ #u * d ^ #s) := by
      apply sum_le_sum
      intro u _
      by_cases hj : q * #u ≤ #s
      · refine (ha u).trans (mul_le_mul_of_nonneg_left ?_ hb)
        refine (pow_le_pow_left₀ h₀ hc #u).trans ?_
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hj) (by positivity)
      · rw [hz u (lt_of_not_ge hj)]
        positivity
    _ = b * (((w+1)*d)^#s) := by
      rw [mul_pow, ← mul_sum, ← sum_mul]
      have hh := prod_add (fun _ : S => w) (fun _ => 1) s
      simp only [prod_const, one_pow, mul_one] at hh
      rw [hh]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) hb

end
end TruthMines.ExponentialRank

module

public import TruthMines.Results.SquarefulTriples.HyperbolaGrid

/-!
# The two leading terms for squares times cubes

Split both axes at the fifth root of the height. The integral parts
of the two power sums exactly cancel the square of the splitting point.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {m n : ℕ} {t z : ℝ}

lemma slice_estimate (hz : 1 ≤ z) (ht : z^5 = t) {r s : ℝ}
    (hr : r ≠ 1) (hr' : 0 ≤ r) (hr'' : r ≤ 2)
    (hm : (m:ℝ)/n = r) (hn : 1/(n:ℝ) = s) (hs : 5*s = 1+r) :
    |(#(slice m n t z):ℝ) - t^s*term r - z^2/(1-r)| ≤ 5*z := by
  have hx := zero_lt_one.trans_le hz
  have ht' : 0 < t := ht ▸ pow_pos hx _
  have he := slice_floor m n ht'.le hx.le
  rw [hm,hn] at he
  have hu := power_sum hz hr hr' hr''
  have ha : t^s*z^(-r) = z := by
    rw [← ht,← rpow_natCast_mul hx.le,← rpow_add hx]
    push_cast
    rw [hs,add_neg_cancel_right,rpow_one]
  have hb : t^s * area r z = z^2/(1-r) := by
    rw [area,← mul_div_assoc,← ht,← rpow_natCast_mul hx.le,← rpow_add hx]
    push_cast
    rw [hs,show 1+r+(1-r) = 2 by ring,rpow_two]
  have hw := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ t^s)
  rw [← abs_of_pos (by positivity : 0 < t^s)] at hw
  rw [← abs_mul,abs_of_pos (by positivity : 0 < t^s),mul_left_comm _ (4:ℝ),ha,
    mul_sub,mul_add,hb] at hw
  rw [abs_le] at he hw ⊢
  constructor <;> linarith

lemma estimate_large (ht : 1 ≤ t) :
    |count t - term (3/2)*t^((1:ℝ)/2) - term (2/3)*t^((1:ℝ)/3)| ≤ 12*t^((1:ℝ)/5) := by
  let z := t^((1:ℝ)/5)
  have hz : 1 ≤ z := one_le_rpow ht (by norm_num)
  have hx := zero_lt_one.trans_le hz
  have he : z^5 = t := fifth_pow (zero_le_one.trans ht)
  have h₁ := slice_estimate (m := 3) (n := 2) hz he
    (by norm_num : (3:ℝ)/2 ≠ 1) (by norm_num) (by norm_num) (by norm_num)
    (show 1/((2:ℕ):ℝ) = 1/2 by norm_num) (by norm_num)
  have h₂ := slice_estimate (m := 2) (n := 3) hz he
    (by norm_num : (2:ℝ)/3 ≠ 1) (by norm_num) (by norm_num) (by norm_num)
    (show 1/((3:ℕ):ℝ) = 1/3 by norm_num) (by norm_num)
  have hu : (⌊z⌋₊:ℝ)^2 ≤ z^2 := pow_le_pow_left₀ (by positivity) (Nat.floor_le hx.le) 2
  have hv : z^2-2*z ≤ (⌊z⌋₊:ℝ)^2 := by
    nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr hz)
      (by linarith [Nat.lt_floor_add_one z] : z-1 ≤ ⌊z⌋₊) 2]
  rw [abs_le] at h₁ h₂ ⊢
  change -(12*z) ≤ _ ∧ _ ≤ 12*z
  rw [show z^2/(1-3/2) = -2*z^2 by ring] at h₁
  rw [show z^2/(1-2/3) = 3*z^2 by ring] at h₂
  have hg := grid_formula hx.le he
  constructor <;> linarith

theorem estimate (ht : 0 ≤ t) :
    |count t - term (3/2)*t^((1:ℝ)/2) - term (2/3)*t^((1:ℝ)/3)| ≤ 12*t^((1:ℝ)/5) := by
  rcases le_or_gt 1 t with h|h
  · exact estimate_large h
  rw [count_small ht h]
  rcases ht.eq_or_lt with rfl|hp
  · norm_num
  have hm := Real.rpow_le_rpow_of_exponent_ge hp h.le (by norm_num : (1:ℝ)/5 ≤ 1/2)
  have hn := Real.rpow_le_rpow_of_exponent_ge hp h.le (by norm_num : (1:ℝ)/5 ≤ 1/3)
  obtain ⟨hl,hu⟩ := term_three_halves
  obtain ⟨ha,hb⟩ := term_two_thirds
  rw [abs_le]
  have ht₂ : 0 < t^((1:ℝ)/2) := by positivity
  have ht₃ : 0 < t^((1:ℝ)/3) := by positivity
  constructor <;> nlinarith

end SquarefulTriples.Hyperbola

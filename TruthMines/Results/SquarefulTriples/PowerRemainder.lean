module

public import TruthMines.Results.SquarefulTriples.PowerSums

/-!
# Power sums at a real endpoint
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {z r : ℝ}

theorem power_sum (hz : 1 ≤ z) (hr : r ≠ 1) (hr' : 0 ≤ r) (hr'' : r ≤ 2) :
    |(∑ i ∈ segment z, (i:ℝ)^(-r)) - (term r + area r z)| ≤ 4 * z^(-r) := by
  let n := ⌊z⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr hz
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx : (n:ℝ) ≤ z := Nat.floor_le (zero_le_one.trans hz)
  have hy : z < n+1 := Nat.lt_floor_add_one _
  obtain ⟨hl,hu⟩ := term_bounds hr hr' hn
  have ha := area_step hr hr' hn' hx
  have h₀ : 0 ≤ area r z - area r n := le_trans
    (mul_nonneg (by positivity) (sub_nonneg.mpr hx)) ha.1
  have h₁ : area r z - area r n ≤ (n:ℝ)^(-r) :=
    ha.2.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have hs : (n:ℝ)^(-r) ≤ 4*z^(-r) := by
    have hz' := zero_lt_one.trans_le hz
    have hm : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    refine le_trans (rpow_le_rpow_of_nonpos (by positivity : 0 < z/2)
      (by linarith : z/2 ≤ n) (by linarith : -r ≤ 0)) ?_
    rw [div_rpow hz'.le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
    have hb := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hr''
    rw [show (2:ℝ)^(2:ℝ) = 4 by norm_num] at hb
    gcongr
  refine le_trans ?_ hs
  unfold lower upper at hl
  unfold upper at hu
  change |(∑ i ∈ Icc 1 n, (i:ℝ)^(-r)) - (term r + area r z)| ≤ _
  rw [abs_le]
  constructor <;> linarith

lemma term_three_halves : 2 ≤ term (3/2) ∧ term (3/2) ≤ 3 := by
  have he := term_bounds (by norm_num : (3:ℝ)/2 ≠ 1) (by norm_num) (by decide : 0 < 1)
  norm_num [lower,upper,area] at he
  exact he

lemma term_two_thirds : -3 ≤ term (2/3) ∧ term (2/3) ≤ -2 := by
  have he := term_bounds (by norm_num : (2:ℝ)/3 ≠ 1) (by norm_num) (by decide : 0 < 1)
  norm_num [lower,upper,area] at he
  exact he

end SquarefulTriples.Hyperbola

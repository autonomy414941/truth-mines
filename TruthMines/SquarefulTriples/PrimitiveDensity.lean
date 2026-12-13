import TruthMines.SquarefulTriples.Scale

/-!
# A uniform positive density of primitive directions

In a primitive class modulo `m` the main term is multiplied by
`∑ (μ d)/d²` restricted to `d` coprime to `m`. A telescoping minorant
suffices for positivity.
-/

open Filter Finset Real ArithmeticFunction

noncomputable section

namespace SquarefulTriples

def factor (m d : ℕ) : ℝ := if Nat.Coprime d m then (moebius d : ℝ) / d^2 else 0

def density (m : ℕ) : ℝ := ∑' d : ℕ, factor m d

lemma factor_bound (m d : ℕ) : |factor m d| ≤ 1 / (d : ℝ)^2 := by
  unfold factor
  split
  · rw [abs_div,abs_of_nonneg (sq_nonneg (d : ℝ))]
    gcongr
    exact_mod_cast abs_moebius_le_one (n := d)
  · rw [abs_zero]
    positivity

lemma factor_summable (m : ℕ) : Summable (factor m) := by
  apply Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  simpa only [Real.norm_eq_abs] using factor_bound m

lemma lower_partial (m n : ℕ) (hn : 3 ≤ n) :
    1/4 + 1/((n : ℝ)-1) ≤ ∑ d ∈ range n, factor m d := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := (abs_le.mp (factor_bound m 2)).1
    have e₀ : factor m 0 = 0 := by simp [factor]
    have e₁ : factor m 1 = 1 := by simp [factor]
    norm_num [Finset.sum_range_succ,e₀,e₁] at h ⊢
    linarith
  | succ n hn ih =>
    rw [sum_range_succ,Nat.cast_succ,add_sub_cancel_right]
    have hp : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hs : 1/(n : ℝ) + 1/(n : ℝ)^2 ≤ 1/((n : ℝ)-1) := by
      have h₀ : 0 < (n : ℝ)-1 := by linarith
      have h₁ : 0 < (n : ℝ) := by linarith
      field_simp
      nlinarith
    linarith [(abs_le.mp (factor_bound m n)).1]

lemma density_pos (m : ℕ) : 0 < density m := by
  apply lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4)
  apply ge_of_tendsto (factor_summable m).hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hp : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans ?_ (lower_partial m n hn)
  exact le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))

def sieveCost : ℝ := 4 * ∑' d : ℕ, 1 / (d : ℝ) ^ (3/2 : ℝ)

lemma sieveCost_nonneg : 0 ≤ sieveCost := by
  unfold sieveCost
  positivity

end SquarefulTriples

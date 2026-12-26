module

public import TruthMines.Results.SparseSeries.Windows

/-!
# Estimates inside a selected window

The bound for the early positions is linear in the scale. In the
next multiplicative interval only a bounded number of terms remain.
Both assertions hold for every fixed upper multiple.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open scoped Classical Topology

namespace Window

variable [Sampling] {P : ℕ → Finset ℕ} {d T : ℕ → ℕ} {M : ℝ} (h : Window P d T M)
include h

theorem fits (W : ℕ) : ∀ᶠ n in along, W*n ≤ 2^(T n) := by
  filter_upwards [h.large, (eventually_ge_atTop W).filter_mono along_le] with n hn hw
  rw [sq] at hn
  exact (Nat.mul_le_mul_right _ hw).trans hn

theorem tends : Tendsto T along atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [h.fits 1, (eventually_ge_atTop (2^k)).filter_mono along_le] with n hn hk
  rw [one_mul] at hn
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hk.trans hn)

theorem early (W : ℕ) (hw : 1 ≤ W) :
    ∀ᶠ n in along, ∀ b : Finset ℕ, b ⊆ P (T n) → (∀ k ∈ b, d k ≤ W*n) →
      (∑ k ∈ b, (d k : ℝ)) ≤ W^2 * M * (n : ℝ) := by
  filter_upwards [h.bound, (eventually_gt_atTop 0).filter_mono along_le] with n hn hn' b hb hd
  refine (sum_le_sum (fun k hk => density_weight hn' hw (hd k hk))).trans ?_
  rw [← Finset.mul_sum, mul_right_comm (W^2 : ℝ) M]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => density_nonneg ..)).trans hn)
    (by positivity)

theorem middle (W : ℕ) :
    ∃ B : ℕ, ∀ᶠ n in along, ∀ b : Finset ℕ, b ⊆ P (T n) →
      (∀ k ∈ b, n ≤ d k ∧ d k ≤ W*n) → #b ≤ B := by
  obtain ⟨B,hB⟩ := exists_nat_gt (W*M)
  refine ⟨B, ?_⟩
  filter_upwards [h.bound, (eventually_gt_atTop 0).filter_mono along_le] with n hn hn' b hb hd
  have he := sum_le_sum (s := b) fun k hk => density_count hn' (hd k hk).1 (hd k hk).2
  rw [sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at he
  exact_mod_cast he.trans ((mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => density_nonneg ..)).trans hn)
    (Nat.cast_nonneg _)).trans hB.le)

end Window

end TruthMines.SparseSeries

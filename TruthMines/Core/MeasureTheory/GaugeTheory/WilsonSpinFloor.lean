module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinShift

/-!
# A one-face lower bound from nonnegative deleted moments

For a short range of Wilson couplings it suffices to retain an adjacent
positive term in each partial sum. No differentiation in the coupling
or convergence of a differentiated series is required.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

open SU2WilsonBessel Filter

variable {b : ℝ}

theorem coeff_one (b : ℝ) : coeff b 1 = 2 * normalizedRatio 1 b := by
  norm_num [coeff]

theorem coeff_step (hb : 0 ≤ b) (hc : b * normalizedRatio 1 b ≤ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    coeff b (k+1) * normalizedRatio 1 b ≤ coeff b k / 2 := by
  have h : adjacentRatio (k+1) b ≤ b / (2 * (((k+1)+1 : ℕ) : ℝ)) := by
    rw [adjacentRatio_eq_cf (k+1)]
    exact div_le_div_of_nonneg_left hb (by positivity)
      (le_add_of_nonneg_right (mul_nonneg hb (adjacentRatio_nonneg _ hb)))
  have ha : normalizedRatio (k+1) b = normalizedRatio k b * adjacentRatio (k+1) b :=
    Finset.prod_range_succ _ _
  have hl : (((k+1)+1 : ℕ) : ℝ) * adjacentRatio (k+1) b ≤ b/2 := by
    linarith only [(le_div_iff₀ (by positivity)).mp h]
  have hm : b * normalizedRatio 1 b ≤ ((k+1 : ℕ) : ℝ) :=
    hc.trans (by exact_mod_cast (show 2 ≤ k+1 by omega))
  unfold coeff
  rw [ha]
  linarith only [mul_le_mul_of_nonneg_right hl
    (mul_nonneg (normalizedRatio_nonneg k hb) (normalizedRatio_nonneg 1 hb)),
    mul_le_mul_of_nonneg_left hm (normalizedRatio_nonneg k hb)]

theorem first_terms (P : Probe) (hp : ∀ j, 0 ≤ P (character j))
    (hb : 0 ≤ b) (hq : normalizedRatio 1 b ≤ 1/2) :
    coeff b 1 / 2 * P (character 2) ≤
      ∑ j ∈ Finset.range 2, term P b (normalizedRatio 1 b) j := by
  have h : (normalizedRatio 1 b)^2 ≤ (1/2:ℝ)^2 :=
    pow_le_pow_left₀ (normalizedRatio_nonneg 1 hb) hq 2
  rw [Finset.sum_range_succ, Finset.sum_range_one,term_zero,term_succ _ _ _ 0,coeff_one]
  norm_num only
  linarith only [mul_le_mul_of_nonneg_right h (hp 1)]

theorem prefix_bound (P : Probe) (hp : ∀ j, 0 ≤ P (character j))
    (hb : 0 ≤ b) (hq : normalizedRatio 1 b ≤ 1/2) (hc : b * normalizedRatio 1 b ≤ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    coeff b k / 2 * P (character (k+1)) ≤
      ∑ j ∈ Finset.range (k+1), term P b (normalizedRatio 1 b) j := by
  induction k, hk using Nat.le_induction with
  | base => exact first_terms P hp hb hq
  | succ k hk ih =>
    rw [Finset.sum_range_succ _ (k+1),term_succ]
    linarith only [ih, mul_le_mul_of_nonneg_right (coeff_step hb hc hk) (hp (k+1)),
      mul_nonneg (coeff_nonneg hb (k+1)) (hp k)]

theorem restored_lower (P : Probe) (hp : ∀ j, 0 ≤ P (character j))
    (hb : 0 ≤ b) (hq : normalizedRatio 1 b ≤ 1/2)
    (hc : b * normalizedRatio 1 b ≤ 2) : 0 ≤ restore P b (normalizedRatio 1 b) := by
  apply ge_of_tendsto (restored P hb _).tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (mul_nonneg (div_nonneg (coeff_nonneg hb k) (by norm_num : (0:ℝ) ≤ 2)) (hp (k+1))).trans
    (prefix_bound P hp hb hq hc (by omega))

end TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

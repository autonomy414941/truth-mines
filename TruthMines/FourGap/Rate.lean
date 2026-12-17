module

public import TruthMines.FourGap.Upper
public import TruthMines.FourGap.Numbers
public import TruthMines.TripleGap.Lower

/-!
# An upper rate strictly below two fifths for binary four-defective designs
-/

@[expose] public section

noncomputable section

namespace TruthMines.FourGap

open Finset Function Real Filter
open scoped Classical

open EvenSums TripleGap

variable {A : Type} [Fintype A] {a b : ℕ}

def factorCost (b : ℕ) : ℝ := 2 * labels 2 + (32 * penalty b) ^ 2

theorem cost_pos (b : ℕ) : 0 < factorCost b := by
  have := labels_nonneg 2
  have := penalty_pos b
  unfold factorCost
  positivity

theorem cost_bound {b n : ℕ} (h : b ≤ n) :
    factorCost b ≤ factorCost 1 * ((n : ℝ) + 1) ^ 2 := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hs : 0 ≤ log (3 / 2 : ℝ) * mu := mul_nonneg (log_nonneg (by norm_num)) mu_pos.le
  have hp : penalty b ≤ penalty 1 * ((n : ℝ) + 1) := by
    have hc : (b : ℝ) ≤ n := by exact_mod_cast h
    unfold penalty
    push_cast
    linarith [mul_le_mul_of_nonneg_left hc hs]
  have hl := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith : (1 : ℝ) ≤ n + 1) (n := 2))
    (labels_nonneg 2)
  have he := pow_le_pow_left₀ (penalty_pos b).le hp 2
  unfold factorCost
  linarith

theorem count_bound {f : A → Word (a + b)} (hc : Design 2 f)
    (hm : exp (b * S4) ≤ (Fintype.card A : ℝ) ^ 2) :
    (Fintype.card A : ℝ) ^ 2 ≤ (8 / 3 : ℝ) ^ (a + b) / L ^ b * factorCost b := by
  let m := (Fintype.card A : ℝ)
  let x (v : A) (i : Fin a) := f v (Fin.castAdd b i)
  let y (v : A) (i : Fin b) := f v (Fin.natAdd a i)
  have he : Blocks 2 x y := Design.blocks hc
  have hm2 : 0 < m ^ 2 := (exp_pos _).trans_le hm
  have hi : Q x y ≤ factorCost b * m ^ 2 := by
    refine (upper_Q he).trans ?_
    have hl := labels_nonneg 2
    have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * labels 2 by positivity)
    change _ * exp _ + (32 * penalty b * m) ^ 2 ≤ _
    change _ * exp _ ≤ _ * m ^ 2 at hh
    unfold factorCost
    linarith
  have hl := (lower_Q x y).trans (mul_le_mul_of_nonneg_left hi (by positivity))
  change gamma ^ b * m ^ 4 ≤ _ at hl
  apply le_of_mul_le_mul_left _ hm2
  apply le_of_mul_le_mul_left _ (pow_pos L_pos b)
  rw [← mul_assoc (m ^ 2) _ (factorCost b), ← mul_div_assoc, ← mul_assoc (L ^ b) _ (factorCost b),
    mul_div_cancel₀ _ (pow_pos L_pos b).ne', pow_add]
  change L ^ b * (m ^ 2 * m ^ 2) ≤ _
  rw [← L_gamma, mul_pow]
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ (8 / 3 : ℝ) ^ b)).trans_eq (by ring))

theorem lengths (n : ℕ) :
    ∃ a b : ℕ, n = a + b ∧ b * S4 ≤ 2 * (n * exponent) ∧
      (8 / 3 : ℝ) ^ n / L ^ b ≤ L * exp (n * exponent) ^ 2 := by
  let b := ⌊(n : ℝ) * fraction⌋₊
  have hb : (b : ℝ) ≤ n * fraction := Nat.floor_le (by unfold fraction; positivity)
  have hn : b ≤ n := by
    exact_mod_cast hb.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by norm_num [fraction]))
  refine ⟨n - b, b, (Nat.sub_add_cancel hn).symm, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hb S4_pos.le,
      mul_le_mul_of_nonneg_left suffix_estimate (Nat.cast_nonneg (α := ℝ) n)]
  have he : (n : ℝ) * fraction < b + 1 := Nat.lt_floor_add_one _
  have := L_pos
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_div (by positivity) (by positivity), log_pow, log_pow, log_mul (by positivity)
    (by positivity), log_pow, log_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_right he.le (show 0 ≤ log L by linarith [log_L.1]),
    mul_le_mul_of_nonneg_left head_estimate (Nat.cast_nonneg (α := ℝ) n)]

/-- Distinguishing all four-element subsets by their ordinary coordinate sums
forces an asymptotic rate at most 0.3994026 bits per coordinate, strictly below 2/5. -/
theorem four_design_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Design 2 f → (Fintype.card A : ℝ) ≤ exp (n * (0.3994026 * log 2)) := by
  let K := L * factorCost 1
  have hk : 0 < K := mul_pos L_pos (cost_pos _)
  apply eventually_atTop.1
  filter_upwards [BinarySidon.exponential_decay 2 (mul_pos (by norm_num : (0 : ℝ) < 2)
    (sub_pos.mpr slack)) (inv_pos.mpr hk)] with n hn
  intro A _ f hf
  by_cases hm : (Fintype.card A : ℝ) ≤ exp (n * exponent)
  · exact hm.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left slack.le (Nat.cast_nonneg _)))
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),
    inv_mul_eq_div, le_div_iff₀ hk, mul_comm] at hn
  obtain ⟨a, b, he, hb, hc⟩ := lengths n
  have hm2 : exp (b * S4) ≤ (Fintype.card A : ℝ) ^ 2 := by
    have hgt : exp (n * exponent) ≤ (Fintype.card A : ℝ) := (lt_of_not_ge hm).le
    have hsq : exp (n * exponent) ^ 2 ≤ (Fintype.card A : ℝ) ^ 2 :=
      pow_le_pow_left₀ (exp_pos _).le hgt 2
    refine (exp_le_exp.mpr hb).trans ?_
    rwa [← exp_nat_mul] at hsq
  have hi : (Fintype.card A : ℝ) ^ 2 ≤ (8 / 3 : ℝ) ^ n / L ^ b * factorCost b := by
    subst n
    exact count_bound hf hm2
  have hl : L * factorCost b ≤ K * ((n : ℝ) + 1) ^ 2 := by
    unfold K
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (cost_bound (show b ≤ n by omega)) L_pos.le
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0 : ℕ)) (by positivity)
  refine hi.trans ((mul_le_mul_of_nonneg_right hc (cost_pos _).le).trans ?_)
  rw [mul_right_comm L]
  refine (mul_le_mul_of_nonneg_right (hl.trans hn) (by positivity)).trans_eq ?_
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  push_cast
  congr 1
  ring

/-- In particular, binary four-subset-sum designs (and hence binary B₄ codes)
have asymptotic rate strictly below 2/5 bits per coordinate. -/
theorem four_design_below_two_fifths :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Design 2 f → (Fintype.card A : ℝ) ≤ exp (n * ((2 / 5 : ℝ) * log 2)) := by
  obtain ⟨N, hN⟩ := four_design_rate
  refine ⟨N, fun n hn A _ f hf ↦ (hN n hn A f hf).trans ?_⟩
  apply exp_le_exp.mpr
  have h2 : (0 : ℝ) ≤ log 2 := log_nonneg (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end TruthMines.FourGap

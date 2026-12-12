module

public import TruthMines.FiniteAdditiveBases.Grid
public import TruthMines.FiniteAdditiveBases.Surplus

/-!
# From interval coverage to the inequalities in the Fourier certificates

The twelve nonzero moments have a common absolute error budget. The
verifiers charge this budget against the exact coefficients of each test.
-/

@[expose] public section

open Finset Complex
open scoped Real

namespace TruthMines.FiniteAdditiveBases

noncomputable section

def δ : ℝ := 41 / 1000000000

def τ : ℝ := 63661977236758 / 100000000000000

def shift (l : ℝ) (j : ℕ) : ℝ := if Even j then 0 else l * τ / j

def μ (A : Finset ℕ) (M j : ℕ) : ℂ := (∑ a ∈ A, root M j ^ a) / A.card

def ν (A : Finset ℕ) (M : ℕ) (l : ℝ) (j : ℕ) : ℂ :=
  ∑ s ∈ range (2 * M), (surplus A M l s : ℂ) * root M j ^ s

def model (z : ℂ) (d : ℝ) : ℂ := z ^ 2 - d * I

variable {A : Finset ℕ} {M j : ℕ} {l : ℝ}

theorem mass (ha : ∀ a ∈ A, a < M) (hk : 0 < A.card) (hm : 0 < M) (l : ℝ) :
    ∑ s ∈ range (2 * M), surplus A M l s = 1 - l + 1 / A.card := by
  have hk' : (A.card : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hm' : (M : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  apply ofReal_injective
  have h := surplus_moment (l := l) ha 1
  simp only [one_pow, mul_one, sum_const, nsmul_eq_mul, card_range] at h
  rw [ofReal_sum, h, ofReal_add, ofReal_sub, ofReal_one, ofReal_div,
      ofReal_one, ofReal_natCast]
  field_simp
  ring

theorem norm_μ (hk : 0 < A.card) (M j : ℕ) : ‖μ A M j‖ ≤ 1 := by
  rw [μ, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity), one_mul]
  exact power_sum_bound A id (norm_root M j)

theorem norm_ν (ha : ∀ a ∈ A, a < M) (hk : 0 < A.card) (hm : 0 < M)
    (h : Covers A M) (hl : l * A.card ^ 2 ≤ 2 * (M : ℝ)) (j : ℕ) :
    ‖ν A M l j‖ ≤ 1 - l + 1 / A.card := by
  rw [← mass ha hk hm]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun s _ => by
    rw [norm_mul, norm_pow, norm_root, one_pow, mul_one, norm_real,
      Real.norm_of_nonneg (surplus_nonneg h hk hl s)]

private theorem tau_error : |2 / π - τ| ≤ 1 / 1000000000000 := by
  unfold τ
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ Real.pi_pos,
    div_le_iff₀ Real.pi_pos]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

private theorem uniform_error (hj : 0 < j) :
    ‖uniform j - (shift 1 j : ℂ) * I‖ ≤ 1 / 1000000000000 := by
  by_cases he : Even j
  · simp [uniform, shift, he]
  simp only [uniform, shift, he, ite_false, one_mul, ← sub_mul, ← ofReal_sub, norm_mul,
    norm_I, mul_one, norm_real, Real.norm_eq_abs]
  rw [mul_comm (j : ℝ), ← div_div, ← sub_div, abs_div,
    abs_of_pos (show 0 < (j : ℝ) from Nat.cast_pos.mpr hj)]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast hj : (1 : ℝ) ≤ j) |>.trans tau_error

private theorem grid_bound (hj : 0 < j) (hj' : j ≤ 12) (hm : 100000000000000 ≤ M) :
    ‖(∑ s ∈ range M, root M j ^ s) / M - (shift 1 j : ℂ) * I‖ ≤ 1 / 1000000000 := by
  have hM : 0 < M := by omega
  have hs : (j : ℝ) * π / M ≤ 1 / 1000000000000 := by
    rw [div_le_iff₀ (by positivity)]
    have hm' : (100000000000000 : ℝ) ≤ M := by exact_mod_cast hm
    have hj'' : (j : ℝ) ≤ 12 := by exact_mod_cast hj'
    linarith [mul_le_mul_of_nonneg_right hj'' Real.pi_pos.le, Real.pi_lt_four]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (uniform j) _).trans ?_
  have h₁ := (grid_error hj hM (hs.trans (by norm_num))).trans hs
  linarith [add_le_add h₁ (uniform_error hj)]

theorem approximation (ha : ∀ a ∈ A, a < M) (hk : 25000000 ≤ A.card)
    (hl : l * A.card ^ 2 ≤ 2 * (M : ℝ)) (hl₀ : 7 / 10 ≤ l) (hl₁ : l ≤ 1)
    (hj : 0 < j) (hj' : j ≤ 12) :
    ‖ν A M l j - model (μ A M j) (shift l j)‖ ≤ δ := by
  have hk' : (25000000 : ℝ) ≤ A.card := by exact_mod_cast hk
  have hk₀ : 0 < (A.card : ℝ) := by linarith
  have hm : 100000000000000 ≤ M := by
    have : (100000000000000 : ℝ) ≤ M := by
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 25000000) hk' 2
      linarith [mul_le_mul_of_nonneg_right hl₀ (sq_nonneg (A.card : ℝ))]
    exact_mod_cast this
  let z := root M j
  let diag := (∑ a ∈ A, z ^ (a + a)) / (A.card : ℂ) ^ 2
  let err := (∑ s ∈ range M, z ^ s) / M - (shift 1 j : ℂ) * I
  have hd : ‖diag‖ ≤ 40 / 1000000000 := by
    unfold diag
    rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    refine (power_sum_bound A (fun a => a + a) (norm_root M j)).trans ?_
    nlinarith
  have he : ‖(l : ℂ) * err‖ ≤ 1 / 1000000000 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ l)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hl₁).trans (grid_bound hj hj' hm)
  have heq : ν A M l j - model (μ A M j) (shift l j) = diag - l * err := by
    have hshift : shift l j = l * shift 1 j := by
      unfold shift
      split <;> ring
    rw [ν, surplus_moment ha, model, hshift, ofReal_mul]
    unfold diag err z μ
    ring
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add hd he).trans (by norm_num [δ]))

theorem model_bound (ha : ∀ a ∈ A, a < M) (h : Covers A M) (hk : 25000000 ≤ A.card)
    (hl : l * A.card ^ 2 ≤ 2 * (M : ℝ)) (hl₀ : 7 / 10 ≤ l) (hl₁ : l ≤ 1)
    (hj : 0 < j) (hj' : j ≤ 12) :
    ‖model (μ A M j) (shift l j)‖ ≤ 1 - l + 2 * δ := by
  have hk₀ : 0 < A.card := by omega
  have hm : 0 < M := by
    obtain ⟨a, ha'⟩ := card_pos.mp hk₀
    exact (Nat.zero_le _).trans_lt (ha a ha')
  have hk' : (25000000 : ℝ) ≤ A.card := by exact_mod_cast hk
  have hδ : 1 / (A.card : ℝ) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    unfold δ
    linarith
  refine (norm_le_norm_sub_add _ (ν A M l j)).trans ?_
  rw [norm_sub_rev]
  linarith [approximation ha hk hl hl₀ hl₁ hj hj', norm_ν ha hk₀ hm h hl j]

/-- The nonnegative scalar generators used by both certificate checkers,
including their explicit error allowances. -/
theorem scalar_tests {z : ℂ} {d r : ℝ} (hd : 0 ≤ d) (hr : r ≤ 1)
    (h : ‖model z d‖ ≤ r + 2 * δ) (p : ℝ) :
    0 ≤ r + d - z.re ^ 2 - z.im ^ 2 + 2 * δ ∧
    0 ≤ r ^ 2 + p ^ 2 - d ^ 2 - 2 * p * (z.re ^ 2 + z.im ^ 2) +
      4 * d * z.re * z.im + 5 * δ := by
  constructor
  · have hh := norm_le_norm_sub_add (z ^ 2) ((d : ℂ) * I)
    rw [norm_pow, Complex.sq_norm, normSq_apply, norm_mul, norm_real, Real.norm_of_nonneg hd,
      norm_I, mul_one] at hh
    unfold model at h
    linarith
  · have hid : ‖model z d‖ ^ 2 =
        (z.re ^ 2 + z.im ^ 2) ^ 2 - 4 * d * z.re * z.im + d ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]
      simp only [model, pow_two, sub_re, sub_im, mul_re, mul_im,
        I_re, I_im, ofReal_re, ofReal_im]
      ring
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [hid] at hs
    unfold δ at hs ⊢
    linarith [sq_nonneg (z.re ^ 2 + z.im ^ 2 - p)]

end

end TruthMines.FiniteAdditiveBases

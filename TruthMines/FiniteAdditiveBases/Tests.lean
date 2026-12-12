module

public import TruthMines.FiniteAdditiveBases.Moments

/-! # Evaluating nonnegative trigonometric polynomials on the two measures

The external certificate checkers expand the test polynomials as weighted
squares. These theorems justify replacing their integrals by expressions
in the basis moments, with the coefficient-wise error charge on the surplus.
-/

@[expose] public section

open Finset Complex

namespace TruthMines.FiniteAdditiveBases

noncomputable section

def test (c : ℝ) (a b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  c + ∑ j ∈ Icc 1 12, (a j * Real.cos (j * θ) + b j * Real.sin (j * θ))

def evaluate (c : ℝ) (a b : ℕ → ℝ) (m : ℝ) (z : ℕ → ℂ) : ℝ :=
  c * m + ∑ j ∈ Icc 1 12, (a j * (z j).re + b j * (z j).im)

def charge (c : ℝ) (a b : ℕ → ℝ) : ℝ :=
  δ * (|c| + ∑ j ∈ Icc 1 12, (|a j| + |b j|))

variable {A : Finset ℕ} {M : ℕ} {l c : ℝ} {a b : ℕ → ℝ}

private theorem integrate (T : Finset ℕ) (w : ℕ → ℝ)
    (h : ∀ s ∈ T, 0 ≤ w s * test c a b (angle M s)) :
    0 ≤ evaluate c a b (∑ s ∈ T, w s)
      (fun j => ∑ s ∈ T, (w s : ℂ) * root M j ^ s) := by
  apply (sum_nonneg h).trans_eq
  simp only [test, evaluate, root_power, re_sum, im_sum, mul_re, mul_im, add_re, add_im,
    ofReal_re, ofReal_im, I_re, I_im, zero_mul, mul_zero, sub_zero, add_zero,
    mul_one, mul_add, mul_sum, sum_add_distrib]
  rw [sum_comm (s := T) (t := Icc 1 12), sum_comm (s := T) (t := Icc 1 12)]
  simp only [mul_left_comm, mul_comm, sum_const_zero, add_zero, zero_add]

theorem basis_test (hk : 0 < A.card) (h : ∀ s ∈ A, 0 ≤ test c a b (angle M s)) :
    0 ≤ evaluate c a b 1 (μ A M) := by
  have hw : ∀ s ∈ A, 0 ≤ (1 / (A.card : ℝ)) * test c a b (angle M s) :=
    fun s hs => mul_nonneg (by positivity) (h s hs)
  have he := integrate A _ hw
  have hk' : (A.card : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold μ
  simpa only [sum_const, nsmul_eq_mul, mul_one_div, div_self hk', ofReal_div, ofReal_one,
    ofReal_natCast, div_mul_eq_mul_div, one_mul, ← Finset.sum_div] using he

private theorem perturb {x y : ℝ} (t : ℝ) (h : |x - y| ≤ δ) :
    t * x ≤ t * y + δ * |t| := by
  have h' := mul_le_mul_of_nonneg_right h (abs_nonneg t)
  rw [← abs_mul] at h'
  linarith [(le_abs_self _).trans h']

theorem surplus_test (ha : ∀ s ∈ A, s < M) (h : Covers A M) (hk : 25000000 ≤ A.card)
    (hl : l * A.card ^ 2 ≤ 2 * (M : ℝ)) (hl₀ : 7 / 10 ≤ l) (hl₁ : l ≤ 1)
    (ht : ∀ s < 2 * M, surplus A M l s ≠ 0 → 0 ≤ test c a b (angle M s)) :
    0 ≤ evaluate c a b (1 - l) (fun j => model (μ A M j) (shift l j)) + charge c a b := by
  have hk₀ : 0 < A.card := by omega
  have hm : 0 < M := by
    obtain ⟨s, hs⟩ := card_pos.mp hk₀
    exact (Nat.zero_le _).trans_lt (ha s hs)
  have hw : ∀ s ∈ range (2 * M), 0 ≤ surplus A M l s * test c a b (angle M s) := by
    intro s hs
    by_cases hz : surplus A M l s = 0
    · simp [hz]
    exact mul_nonneg (surplus_nonneg h hk₀ hl s) (ht s (mem_range.mp hs) hz)
  have he := integrate _ _ hw
  rw [mass ha hk₀ hm] at he
  have herr : |1 - l + 1 / A.card - (1 - l)| ≤ δ := by
    have hk' : (25000000 : ℝ) ≤ A.card := by exact_mod_cast hk
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    unfold δ
    linarith
  apply he.trans
  unfold evaluate charge
  rw [mul_add δ, mul_sum, add_add_add_comm, ← sum_add_distrib]
  apply add_le_add (perturb c herr)
  apply sum_le_sum
  intro j hj
  obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
  have hh := approximation ha hk hl hl₀ hl₁ hj₁ hj₂
  rw [mul_add δ, add_add_add_comm (a j * _) (b j * _) (δ * _) (δ * _)]
  exact add_le_add (perturb (a j) ((abs_re_le_norm _).trans hh))
    (perturb (b j) ((abs_im_le_norm _).trans hh))

end

end TruthMines.FiniteAdditiveBases

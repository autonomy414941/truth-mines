module

public import TruthMines.Results.PositiveTwists.GammaLog

/-! # Uniform horizontal majorants and the gain of arbitrary powers in a vertical strip -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Growth

open scoped Classical

variable {q : ℕ} {s z : ℂ} {ℓ : Nat.Primes}

theorem gamma_le (hz : 0 < z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Gamma_eq_integral hz, GammaIntegral, Real.Gamma_eq_integral hz]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, norm_cpow_eq_rpow_re_of_pos ht,
    sub_re, one_re]

theorem gamma_bounded : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∀ y : ℝ, 1/4 ≤ y →
    y ≤ 5/4 + n → Real.Gamma y ≤ C * (1+y)^n := by
  have hc := Real.differentiableOn_Gamma_Ioi.continuousOn.mono
    (show Icc (1/4:ℝ) (5/4) ⊆ Ioi 0 from fun _ h => lt_of_lt_of_le (by norm_num) h.1)
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let C := max 1 D
  have hC : 1 ≤ C := le_max_left _ _
  have hp := zero_lt_one.trans_le hC
  have he (y : ℝ) (hy : 1/4 ≤ y) (he : y ≤ 5/4) : Real.Gamma y ≤ C :=
    (le_abs_self _).trans ((hD y ⟨hy,he⟩).trans (le_max_right _ _))
  refine ⟨C,hC,?_⟩
  intro n
  induction n with
  | zero =>
    intro y hy hu
    simpa using he y hy (by simpa using hu)
  | succ n ih =>
    intro y hy hu
    have h1 : 0 < y := by linarith
    by_cases ht : y ≤ 5/4
    · exact (he y hy ht).trans
        (le_mul_of_one_le_right hp.le (one_le_pow₀ (by linarith)))
    have h2 : 0 < y-1 := by linarith
    have hi := ih (y-1) (by linarith) (by push_cast at hu; linarith)
    rw [show Real.Gamma y = (y-1)*Real.Gamma (y-1) by
      rw [← Real.Gamma_add_one h2.ne', sub_add_cancel], pow_succ', mul_left_comm]
    exact mul_le_mul (by linarith) (hi.trans (by gcongr; linarith))
      (Real.Gamma_pos_of_pos h2).le (by positivity)

theorem gamma_decay (n : ℕ) (hz : 0 < z.re) :
    ‖z‖^n * ‖Gamma z‖ ≤ Real.Gamma (z.re+n) := by
  induction n generalizing z with
  | zero => simpa using gamma_le hz
  | succ n ih =>
    have hn : z ≠ 0 := by rintro rfl; simp at hz
    have hh := ih (z := z+1) (by rw [add_re, one_re]; linarith)
    have hs : ‖z‖ ≤ ‖z+1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
        ← normSq_eq_norm_sq, normSq_apply, normSq_apply, add_re, one_re,
        add_im, one_im, add_zero]
      nlinarith
    rw [Gamma_add_one _ hn, norm_mul, add_re, one_re] at hh
    rw [pow_succ, mul_assoc, Nat.cast_succ, add_comm (n:ℝ), ← add_assoc z.re]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs _)
      (by positivity)).trans hh

end Growth

end TruthMines.Results.PositiveTwists

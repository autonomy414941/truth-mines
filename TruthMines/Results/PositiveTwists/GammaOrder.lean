module

public import TruthMines.Results.PositiveTwists.Horizontal

/-! # Uniform bounds for real gamma and for the arguments after translation -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Growth

open scoped Classical

variable {q : ℕ} {s z : ℂ} {ℓ : Nat.Primes}

open Infinity

theorem real_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 1/4 ≤ y → Real.Gamma y ≤ Real.exp (K * gauge y) := by
  obtain ⟨C,hC,h⟩ := gamma_bounded
  have hp := zero_lt_one.trans_le hC
  refine ⟨Real.log C + 1, add_nonneg (Real.log_nonneg hC) zero_le_one, ?_⟩
  intro y hy
  have h₁ : 0 ≤ y := by linarith
  have hc := Nat.le_ceil y
  have hu := Nat.ceil_lt_add_one h₁
  have he := h ⌈y⌉₊ y hy (by linarith)
  have hlog := Real.log_nonneg (show 1 ≤ 1+y by linarith)
  have h₂ := le_mul_of_one_le_right (Real.log_nonneg hC) (gauge_ge y)
  have h₃ : (⌈y⌉₊:ℝ) * Real.log (1+y) ≤ gauge y := by
    rw [gauge, abs_of_nonneg h₁]
    exact mul_le_mul (by linarith) (by linarith) hlog (by positivity)
  refine he.trans ?_
  rw [← Real.exp_log hp, ← Real.exp_log (by positivity : 0 < 1+y),
    ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Real.log_exp]
  linarith

theorem argument_large (χ : DirichletCharacter ℂ q) {w : ℂ} (hw : w.re = 0) (hs : 1/2 ≤ s.re) :
    1/4 ≤ (argument χ (s+w)).re := by
  rw [arg_re, add_re, hw]
  linarith [(parity_bounds χ).1]

theorem gamma_translate (χ : DirichletCharacter ℂ q) {w : ℂ} (hw : w.re = 0) (n : ℕ) :
    Bound (fun s => Real.Gamma ((argument χ (s+w)).re+n)) := by
  obtain ⟨K,hK,h⟩ := real_bound
  let L : ℝ := n+2
  have hL : 1 ≤ L := by unfold L; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := zero_lt_one.trans_le hL
  have hlog := Real.log_nonneg hL
  refine ⟨K * (L * (1+Real.log L)), by positivity, ?_⟩
  intro s hs
  have ha := argument_large χ hw hs
  have hn := Nat.cast_nonneg (α := ℝ) n
  have he : 1/4 ≤ (argument χ (s+w)).re+n := by linarith
  refine (h _ he).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK
  apply gauge_scale hL
  rw [abs_of_pos (by linarith : 0 < (argument χ (s+w)).re+n),
    abs_of_pos (by linarith : 0 < s.re), arg_re, add_re, hw]
  unfold L
  linarith [(parity_bounds χ).2, mul_nonneg hn (by linarith : 0 ≤ s.re)]

theorem argument_norm (χ : DirichletCharacter ℂ q) {w : ℂ} (hw : w.re = 0) (hs : 1/2 ≤ s.re) :
    1+‖s‖ ≤ (10+4*‖w‖) * ‖argument χ (s+w)‖ := by
  have h := (argument_large χ hw hs).trans (re_le_norm _)
  have he : s = 2 * argument χ (s+w) - (parity χ : ℂ) - w := by unfold argument; ring
  have hn := norm_sub_le ((2:ℂ) * argument χ (s+w) - (parity χ : ℂ)) w
  rw [← he] at hn
  have hu := norm_sub_le ((2:ℂ) * argument χ (s+w)) (parity χ : ℂ)
  rw [norm_mul, norm_ofNat, Complex.norm_of_nonneg (parity_bounds χ).1] at hu
  linarith [(parity_bounds χ).2, mul_le_mul_of_nonneg_left h (norm_nonneg w)]

end Growth

end TruthMines.Results.PositiveTwists

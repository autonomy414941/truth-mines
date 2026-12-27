module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SlabContrast
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Rational majorants and minorants for the swap loss

For identical positive slabs the loss is one minus the hyperbolic
secant of the log odds. The polynomial inequalities below have free
real parameters. They can be optimized *after* taking expectations,
using just the even moments of the log odds. Bounds involving the log
require positivity only where the inequalities are applied.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SlabContrast

/-- The log odds of the two assignments. -/
def odds (a b : ℝ) : ℝ := Real.log (a/b)

def defect (x : ℝ) : ℝ := 1-1/Real.cosh x

theorem loss_defect {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    loss a b + loss a b = defect (odds a b) := by
  rw [defect, odds, Real.cosh_eq, Real.exp_neg, Real.exp_log (div_pos ha hb),
    inv_div, loss]
  have h : 0 < a^2 + b^2 := by positivity
  field_simp
  ring

private def c (x : ℝ) (j : ℕ) : ℝ := x^(2*j) / (Nat.factorial (2*j) : ℝ)

private theorem tail_sum (x : ℝ) (n : ℕ) :
    HasSum (fun j => c x (j+n)) (Real.cosh x - ∑ i ∈ Finset.range n, c x i) :=
  (hasSum_nat_add_iff n).mpr (by rw [sub_add_cancel]; exact Real.hasSum_cosh x)

private theorem c_pos (x : ℝ) (j : ℕ) : 0 ≤ c x j := by
  unfold c
  rw [pow_mul]
  exact div_nonneg (pow_nonneg (sq_nonneg _) _) (by positivity)

theorem cosh_lower (x : ℝ) : 1+x^2/2+x^4/24 ≤ Real.cosh x := by
  have h := HasSum.nonneg (fun j => c_pos x (j+3)) (tail_sum x 3)
  norm_num [Finset.sum_range_succ, c, Nat.factorial] at h
  linarith only [h]

private theorem step (x : ℝ) (j : ℕ) :
    c x (j+2) ≤ x^2/12 * c x (j+1) := by
  let n := 2*(j+1)
  have hn : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by unfold n; omega)
  have hp : 12 ≤ ((n:ℝ)+2)*(n+1) := by nlinarith
  have h : 0 ≤ x^2*c x (j+1) := mul_nonneg (sq_nonneg x) (c_pos _ _)
  have he : c x (j+2) = x^2*c x (j+1)/(((n:ℝ)+2)*(n+1)) := by
    rw [c, c, show 2*(j+2) = n+2 by unfold n; omega, pow_add, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    change x^n * x^2 / _ = x^2*(x^n/(n.factorial:ℝ)) / _
    field_simp
    ring
  rw [he, show x^2/12*c x (j+1) = x^2*c x (j+1)/12 by ring]
  exact div_le_div_of_nonneg_left h (by norm_num) hp

theorem cosh_upper (x : ℝ) : (1-x^2/12)*Real.cosh x ≤ 1+5*x^2/12 := by
  have h := hasSum_le (step x) (tail_sum x 2) ((tail_sum x 1).mul_left (x^2/12))
  norm_num [Finset.sum_range_succ, c, Nat.factorial] at h
  linarith only [h]

/-- The simple second-moment majorant and its sixth-order improvement. -/
theorem defect_upper (x : ℝ) :
    defect x ≤ x^2/2 - (5/24)*x^4/(1+5*x^2/12) := by
  have hc := Real.cosh_pos x
  have hd : 0 < 1+5*x^2/12 := by positivity
  unfold defect
  field_simp
  linarith only [cosh_upper x]

theorem defect_lower (x : ℝ) :
    x^2/2 - (5/24)*x^4/(1+2*x^2/5) ≤ defect x := by
  have hc := Real.cosh_pos x
  have hd : 0 < 1+2*x^2/5 := by positivity
  have h : 0 ≤ 1-x^2/10+x^4/120 := by nlinarith [sq_nonneg (x^2-6)]
  have g := mul_le_mul_of_nonneg_left (cosh_lower x) h
  unfold defect
  field_simp
  linarith only [g, show 0 ≤ x^8 by positivity]

theorem majorant (x t : ℝ) :
    defect x ≤ x^2/2 - (5/24)*((2*t-t^2)*x^4 - (5/12)*t^2*x^6) := by
  apply (defect_upper x).trans
  have hd : 0 < 1+5*x^2/12 := by positivity
  field_simp
  linarith only [sq_nonneg (x^2*(1-t*(1+5*x^2/12)))]

theorem minorant (x t : ℝ) :
    (-x^2+25*((2*t-t^2)*x^2 - (2/5)*t^2*x^4))/48 ≤ defect x := by
  apply le_trans _ (defect_lower x)
  have hd : 0 < 1+2*x^2/5 := by positivity
  field_simp
  linarith only [sq_nonneg (x*(1-t*(1+2*x^2/5)))]

/-- Useful also at large log odds where the quartic approximation is poor. -/
theorem large_minorant (x t : ℝ) :
    (2*t-2*t^2)*x^2 - t^2*x^4 ≤ defect x := by
  have hc := Real.cosh_pos x
  have hd : 0 < 2+x^2 := by positivity
  calc
    _ ≤ x^2/(2+x^2) := by
      rw [le_div_iff₀ hd]
      linarith only [sq_nonneg (x*(1-t*(2+x^2)))]
    _ ≤ _ := by
      unfold defect
      field_simp
      linarith only [cosh_lower x, show 0 ≤ x^4 by positivity]

end TruthMines.Core.MeasureTheory.GaugeTheory.SlabContrast

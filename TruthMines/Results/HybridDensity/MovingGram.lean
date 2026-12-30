module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Results.HybridDensity.Linear
public import TruthMines.Results.HybridDensity.Gram

/-!
# The Gram inequality with a moving weight

Removing the first Dirichlet coefficient on the column side retains
the full weighted Dirichlet series on the row side.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (poly)

open HybridDensity Complex Finset
open scoped ComplexConjugate

def tail (a : ℕ → ℂ) (n : ℕ) : ℂ := if n = 1 then 0 else a n

def column (a : ℕ → ℂ) (h : ℝ) (n : ℕ) : ℂ := tail a n / (weight h n : ℂ)

variable {d : ℕ} {h δ : ℝ}

private theorem column_eval (a : ℕ → ℂ) (x : Twist) (hh : 0 < h) (s : ℂ)
    (N : ℕ) (w : ℕ → ℝ) (r : ℝ) :
    poly (twist x (tail a)) N w s =
      ∑ n ∈ Icc 1 N, col (column a h) r n * row x s r n * (weight h n * w n : ℝ) := by
  rw [eval_poly _ _ _ _ _ r]
  refine sum_congr rfl fun n _ => ?_
  have hn : (weight h n : ℂ) ≠ 0 := ofReal_ne_zero.mpr (weight_pos hh n).ne'
  rw [col,col,column,ofReal_mul]
  field_simp

private theorem row_eval (x y : Twist) (h : ℝ) (s u : ℂ) (N : ℕ) (w : ℕ → ℝ) (r : ℝ) :
    (∑ n ∈ Icc 1 N, row x s r n * conj (row y u r n) * (weight h n * w n : ℝ)) =
      poly (rows (quotient x y) h) N w (s + conj u - 2 * (r : ℂ)) := by
  rw [pair_identity x y s u N (fun n => weight h n * w n) r]
  refine sum_congr rfl fun n hn => ?_
  have h1 := (mem_Icc.mp hn).1
  rw [rows_apply _ _ (show n ≠ 0 by omega),ofReal_mul]
  ring

private theorem column_energy (F : Family d) (hh : 0 < h) (hδ : 0 ≤ δ) (v : ℝ) (N : ℕ)
    {w : ℕ → ℝ} (hw : ∀ n, w n ≤ 1) :
    (∑ n ∈ Icc 1 N, ‖col (column (shifted F v) h) ((1+δ)/2) n‖^2 * (weight h n * w n)) ≤
      ∑ n ∈ Icc 1 N, localEnergy F h v n := by
  refine sum_le_sum fun n hn => ?_
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hn0 : 0 < (n:ℝ) := by linarith
  have hW := weight_pos hh n
  rw [← mul_assoc]
  refine (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hW.le) (hw n)).trans ?_
  by_cases h1 : n = 1
  · simp only [col,column,tail,ite_eq_left h1,zero_div,zero_mul,norm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact localEnergy_nonneg F hh v n
  rw [col, column, tail, ite_eq_right h1, norm_mul, mul_pow, norm_div, norm_real,
    Real.norm_eq_abs,abs_of_pos hW,← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn0,
    neg_re, ofReal_re,← Real.rpow_mul_natCast hn0.le]
  rw [show -((1+δ)/2) * (↑(2:ℕ) : ℝ) = -(1+δ) by push_cast; ring]
  have hp := Real.rpow_le_rpow_of_exponent_le hn1 (show -(1+δ) ≤ -1 by linarith)
  rw [Real.rpow_neg_one] at hp
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
    hW.le).trans (le_of_eq ?_)
  simp only [localEnergy,ArithmeticFunction.coe_mk]
  field_simp

theorem moving_gram {ι : Type*} (J : Finset ι) (x : ι → Twist) (s : ι → ℂ)
    (F : Family d) (hh : 0 < h) (hδ : 0 ≤ δ) (v : ℝ) (N : ℕ) {w : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) :
    (∑ j ∈ J, ‖poly (twist (x j) (tail (shifted F v))) N w (s j)‖)^2 ≤
      (∑ n ∈ Icc 1 N, localEnergy F h v n) * ∑ j ∈ J, ∑ l ∈ J,
        ‖poly (rows (quotient (x j) (x l)) h) N w
          (s j + conj (s l) - 2 * (((1 + δ) / 2 : ℝ) : ℂ))‖ := by
  let r := (1+δ)/2
  have hg := gram_firstMoment (Icc 1 N) J (col (column (shifted F v) h) r)
    (fun j => row (x j) (s j) r) (w := fun n => weight h n * w n)
    (fun n _ => mul_nonneg (weight_pos hh n).le (hw n).1)
  simp_rw [row_eval] at hg
  simp_rw [column_eval _ _ hh _ _ _ r]
  refine hg.trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _))
  exact column_energy F hh hδ v N (fun n => (hw n).2)

end TruthMines.Results.HybridDensity.LogFree

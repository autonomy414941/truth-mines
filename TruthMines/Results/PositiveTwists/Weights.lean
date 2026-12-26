module

public import TruthMines.Results.PositiveTwists.Statement.Rows
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Logarithmic weights and the slope reserve -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

@[simp] theorem dual_dual (D : Rows ι) (i : ι) : D.dual (D.dual i) = i := D.symm i

theorem sign_mul (D : Rows ι) (i : ι) : D.sign i * D.sign (D.dual i) = 1 := by
  rw [D.sign_dual, Complex.mul_conj, ← Complex.sq_norm, D.sign_unit]
  norm_num

theorem height_ge (D : Rows ι) (L : ℝ) (i : ι) (t : ℝ) :
    L ≤ D.height L i t := by
  unfold height
  have h := Real.log_nonneg (show 1 ≤ 1 + |t| by simp)
  linarith [D.q_nonneg i]

theorem height_one (D : Rows ι) (hL : 1 ≤ L) (i : ι) (t : ℝ) :
    1 ≤ D.height L i t := hL.trans (D.height_ge L i t)

theorem hpos (D : Rows ι) (hL : 1 ≤ L) (i : ι) (t : ℝ) :
    0 < D.height L i t := zero_lt_one.trans_le (D.height_one hL i t)

theorem height_add (D : Rows ι) (L : ℝ) (i : ι) (x y : ℝ) :
    D.height L i (x+y) ≤ D.height L i x + Real.log (1+|y|) := by
  have h : 1+|x+y| ≤ (1+|x|)*(1+|y|) := by
    nlinarith [abs_add_le x y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity)] at h'
  unfold height
  linarith

theorem height_close (D : Rows ι) (hL : 1 ≤ L) (i : ι) {x y : ℝ} (hxy : |x-y| ≤ 1) :
    D.height L i x ≤ 2 * D.height L i y := by
  have h := D.height_add L i y (x-y)
  rw [add_sub_cancel] at h
  linarith [D.height_one hL i y, Real.log_le_sub_one_of_pos (show 0 < 1+|x-y| by positivity)]

@[simp] theorem height_dual (D : Rows ι) (L : ℝ) (i : ι) (t : ℝ) :
    D.height L (D.dual i) t = D.height L i t := by simp [height, q_dual]

@[simp] theorem height_neg (D : Rows ι) (L : ℝ) (i : ι) (t : ℝ) :
    D.height L i (-t) = D.height L i t := by simp [height]

@[simp] theorem decay_dual (D : Rows ι) (i : ι) (t : ℝ) :
    D.decay (D.dual i) t = D.decay i t := by simp [decay, q_dual]

@[simp] theorem decay_neg (D : Rows ι) (i : ι) (t : ℝ) :
    D.decay i (-t) = D.decay i t := by simp [decay]

@[simp] theorem decay_key (D : Rows ι) (t : ℝ) :
    D.decay D.key t = 1 / (1+|t|)^2 := by simp [decay, q_key]

theorem dpos (D : Rows ι) (i : ι) (t : ℝ) : 0 < D.decay i t := by unfold decay; positivity

theorem decay_le (D : Rows ι) (i : ι) (t : ℝ) : D.decay i t ≤ 1/(1+|t|)^2 := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_one_iff.mpr
  rw [neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (by linarith [D.exponent]) (D.q_nonneg i))

theorem decay_one (D : Rows ι) (i : ι) (t : ℝ) : D.decay i t ≤ 1 :=
  (D.decay_le i t).trans (div_le_self zero_le_one (by nlinarith [abs_nonneg t]))

theorem height_zero (D : Rows ι) (L : ℝ) : D.height L D.key 0 = L := by
  simp [height, q_key]

theorem slope_le (D : Rows ι) (A : ℝ) :
    10000000 * A + 10000000 * D.β ≤ D.slope A := by
  unfold slope
  norm_num
  linarith

theorem decay_exp (D : Rows ι) (hL : 1 ≤ L) (i : ι) (t : ℝ) :
    Real.exp (-(D.β+2) * D.height L i t) ≤ D.decay i t := by
  have hq := D.q_nonneg i
  have hlog := Real.log_nonneg (show 1 ≤ 1+|t| by simp)
  have hb := D.exponent
  calc
    _ ≤ Real.exp (-D.β * D.q i - 2 * Real.log (1+|t|)) := by
      apply Real.exp_le_exp.mpr
      unfold height
      nlinarith [mul_nonneg (show 0 ≤ D.β by linarith) hlog,
        mul_nonneg (show 0 ≤ D.β by linarith) (show 0 ≤ L by linarith)]
    _ = _ := by rw [Real.exp_sub, two_mul, Real.exp_add, Real.exp_log (by positivity), decay, sq]

end Rows

end TruthMines.Results.PositiveTwists

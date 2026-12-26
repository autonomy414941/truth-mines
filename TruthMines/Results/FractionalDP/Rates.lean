module

public import TruthMines.Results.FractionalDP.Tuples

/-!
# Parameters for the independent set distribution
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.FractionalDP

variable {V : Type*}

/-- The initial mass of a predecessor set is at most L/2. Live weights
are capped at c before each decision. The parameter b pays for rows
of large weighted degree in the neighborhood. -/
structure Rates (t d : ℕ) where
  L : ℝ
  p : ℝ
  c : ℝ
  a : ℝ
  b : ℝ
  δ : ℝ
  log_pos : 0 < L
  init_pos : 0 < p
  init_le : p ≤ c
  cap : c ≤ 1/4
  small_pos : 0 < a
  large_nn : 0 ≤ b
  err_pos : 0 < δ
  err_le : δ < 1/4
  start : d*p ≤ L/2
  safe : p * Real.exp ((1 + 2*c)*L) ≤ c
  discount : t * (2*c) ≤ a/2
  large : 2*c*(2*L) ≤ b*(a/2)^t
  budget : 2*(a*(2*L) + b*(t*(2*L)^t)) ≤ δ*L

namespace Rates

variable {t d : ℕ} (A : Rates t d)

theorem cap_pos : 0 < A.c := A.init_pos.trans_le A.init_le

theorem coef_pos : 0 < 1+2*A.c := by have := A.cap_pos; positivity

/-- Weights can overshoot the cap on their last update. -/
def Good (w : V → ℝ) : Prop :=
  ∀ j, 0 ≤ w j ∧ w j ≤ 2*A.c

variable {A} {w : V → ℝ}

theorem Good.nn (h : A.Good w) (i : V) : 0 ≤ w i := (h i).1

theorem Good.ub (h : A.Good w) (i : V) : w i ≤ 2*A.c := (h i).2

variable (A)

def prob (z : ℝ) := if z ≤ A.c then z else 0

theorem prob_cap (z : ℝ) : A.prob z ≤ A.c := by
  unfold prob
  split
  · assumption
  exact A.cap_pos.le

theorem prob_nn {z : ℝ} (hz : 0 ≤ z) : 0 ≤ A.prob z := by
  unfold prob
  split
  · exact hz
  exact le_rfl

theorem prob_le {z : ℝ} (hz : 0 ≤ z) : A.prob z ≤ z := by
  unfold prob
  split
  · exact le_rfl
  exact hz

theorem rest_pos {q : ℝ} (hq : q ≤ A.c) : 0 < 1-q := by linarith [A.cap]

theorem scale_le {q : ℝ} (h : 0 ≤ q) (hq : q ≤ A.c) :
    1/(1-q) ≤ Real.exp ((1+2*A.c)*q) := by
  have hc : 0 ≤ 1-2*q := by linarith [A.cap]
  apply le_trans _ (Real.add_one_le_exp _)
  rw [div_le_iff₀ (A.rest_pos hq)]
  nlinarith [mul_nonneg h (mul_nonneg h hc),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) h) (A.rest_pos hq).le]

/-- Desired density before accounting for simultaneous concentration. -/
def target : ℝ := A.p * (1/2 - A.δ)

end Rates

end TruthMines.Results.FractionalDP

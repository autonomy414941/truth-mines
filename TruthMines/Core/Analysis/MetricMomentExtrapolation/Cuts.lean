/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.MetricMomentExtrapolation.Threshold
import Mathlib.Data.Finset.Max

@[expose] public noncomputable section

namespace TruthMines.Core.Analysis.MetricMomentExtrapolation

open Finset MeasureTheory Set

variable {n : ℕ} {A : Fin n → Fin n → ℝ} {C : ℝ}

def cutIndicator (s : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ s then 1 else 0

def CutBound (A : Fin n → Fin n → ℝ) (C : ℝ) : Prop :=
  ∀ s : Finset (Fin n), pairMean (fun i j => |cutIndicator s i - cutIndicator s j|) ≤
    C * stepMean A (fun i j => |cutIndicator s i - cutIndicator s j|)

def ScalarBound (A : Fin n → Fin n → ℝ) (C : ℝ) : Prop :=
  ∀ f : Fin n → ℝ, pairMean (fun i j => |f i - f j|) ≤
    C * stepMean A (fun i j => |f i - f j|)

theorem cut_of_poincare {X : Type*} [PseudoMetricSpace X] {q : ℝ} (hq : 0 < q)
    (h : Poincare A X q C) (a b : X) (hab : 0 < dist a b) : CutBound A C := by
  intro s
  let x (i : Fin n) := if i ∈ s then a else b
  have hx (i j : Fin n) : dist (x i) (x j)^q =
      (dist a b)^q * |cutIndicator s i - cutIndicator s j| := by
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp [x, cutIndicator, hi, hj, Real.zero_rpow hq.ne', dist_comm b a]
  have hp := h x
  simp_rw [hx, pair_mul_const, step_mul_const] at hp
  exact (mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos hab q)).mp (by simpa only [mul_left_comm] using hp)

/-- Finite-function coarea follows from the same threshold indicator used
in the common random-radius truncation. -/
theorem scalar_of_cut (_hA : SymmetricStochastic A) (_hC : 0 ≤ C)
    (h : CutBound A C) : ScalarBound A C := by
  intro f
  let r := (∑ i, |f i|)+1
  have hf (i : Fin n) : -r < f i ∧ f i < r := by
    have hh : |f i| ≤ ∑ j, |f j| := single_le_sum (fun j _ => abs_nonneg (f j)) (mem_univ i)
    dsimp [r]
    constructor <;> linarith [hh, abs_nonneg (f i), le_abs_self (f i), neg_abs_le (f i)]
  let ν := thresholdMeasure (-r) r
  let s (R : ℝ) : Finset (Fin n) := Finset.univ.filter (fun i => f i ≤ R)
  have hpoint (R : ℝ) : pairMean (fun i j => gapIndicator (f i) (f j) R) ≤
      C * stepMean A (fun i j => gapIndicator (f i) (f j) R) := by
    have hh := h (s R)
    simp only [cutIndicator, s, mem_filter, Finset.mem_univ, true_and] at hh
    simp_rw [gap_eq_abs]
    exact hh
  have hi (i j : Fin n) : Integrable (gapIndicator (f i) (f j)) ν :=
    gap_integrable _ _ _ _
  have h' := integral_mono (integrable_pair _ hi) ((integrable_step A _ hi).const_mul C) hpoint
  rw [integral_pair _ hi, integral_const_mul, integral_step _ _ hi] at h'
  have he (i j : Fin n) : (∫ R, gapIndicator (f i) (f j) R ∂ν) = |f i-f j| :=
    gap_integral_eq (lt_min (hf i).1 (hf j).1) (max_le (hf i).2.le (hf j).2.le)
  simpa only [he] using h'

theorem scalar_of_poincare {X : Type*} [PseudoMetricSpace X] {q : ℝ}
    (hq : 0 < q) (hA : SymmetricStochastic A) (hC : 0 ≤ C)
    (h : Poincare A X q C) (a b : X) (hab : 0 < dist a b) : ScalarBound A C :=
  scalar_of_cut hA hC (cut_of_poincare hq h a b hab)

end TruthMines.Core.Analysis.MetricMomentExtrapolation

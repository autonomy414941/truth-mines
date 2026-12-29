/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.MetricMomentExtrapolation.Definitions
import TruthMines.Core.Analysis.MetricMomentExtrapolation.Downward
import TruthMines.Core.Analysis.MetricMomentExtrapolation.Upward
import Mathlib.Topology.MetricSpace.Snowflaking

namespace TruthMines.Core.Analysis.MetricMomentExtrapolation

open Metric

universe u
variable {n : ℕ} {A : Fin n → Fin n → ℝ} {X : Type u} [PseudoMetricSpace X]

private theorem snowflake_iff {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (t C : ℝ) :
    Poincare A (Snowflaking X p hp hp1) t C ↔ Poincare A X (p*t) C := by
  constructor
  · intro h x
    have h' := h (fun i => (Snowflaking.toSnowflaking (x i) : Snowflaking X p hp hp1))
    change pairMean (fun i j => (dist (x i) (x j)^p)^t) ≤
      C * stepMean A (fun i j => (dist (x i) (x j)^p)^t) at h'
    simpa only [← Real.rpow_mul dist_nonneg] using h'
  · intro h x
    have h' := h (fun i => (x i).val)
    change pairMean (fun i j => (dist (x i).val (x j).val^p)^t) ≤
      C * stepMean A (fun i j => (dist (x i).val (x j).val^p)^t)
    simpa only [← Real.rpow_mul dist_nonneg] using h'

private theorem downConst_nonneg (t : ℝ) : 0 ≤ downConst t :=
  le_trans (by norm_num) (le_max_left _ _)

public theorem universalMetricMomentComparison :
    ∀ (n : ℕ), 0 < n → ∀ (A : Fin n → Fin n → ℝ), SymmetricStochastic A →
    ∀ (X : Type u) [PseudoMetricSpace X], ∀ p q : ℝ, 0 < p → p ≤ q →
    ∀ C : ℝ, 0 ≤ C →
      (Poincare A X q C → Poincare A X p (downBound p q C)) ∧
      (Poincare A X p C → Poincare A X q (upBound p q C)) := by
  intro n hn A hA X inst p q hp hpq C hC
  by_cases hp1 : p ≤ 1
  · have ht : 1 ≤ q/p := (le_div_iff₀ hp).2 (by simpa using hpq)
    have hpt : p*(q/p) = q := by field_simp
    have hfirst : Poincare A (Snowflaking X p hp hp1) 1 C ↔ Poincare A X p C := by
      simpa using (snowflake_iff (A := A) (X := X) hp hp1 1 C)
    have hnth : Poincare A (Snowflaking X p hp hp1) (q/p) C ↔ Poincare A X q C := by
      simpa only [hpt] using (snowflake_iff (A := A) (X := X) hp hp1 (q/p) C)
    constructor
    · intro h
      have hd := downward_extrapolation hn hA hC ht (hnth.mpr h)
      simpa only [downBound, ite_eq_left hp1, mul_one] using
        (snowflake_iff (A := A) (X := X) hp hp1 1 _).mp hd
    · intro h
      have hu := upward_extrapolation hn hA hC ht (hfirst.mpr h)
      simpa only [upBound, ite_eq_left hp1, hpt] using
        (snowflake_iff (A := A) (X := X) hp hp1 (q/p) _).mp hu
  · have hp' : 1 ≤ p := le_of_lt (lt_of_not_ge hp1)
    have hq' : 1 ≤ q := hp'.trans hpq
    constructor
    · intro h
      have hd := downward_extrapolation hn hA hC hq' h
      have hu := upward_extrapolation hn hA (mul_nonneg (downConst_nonneg q) hC) hp' hd
      simpa only [downBound, ite_eq_right hp1] using hu
    · intro h
      have hd := downward_extrapolation hn hA hC hp' h
      have hu := upward_extrapolation hn hA (mul_nonneg (downConst_nonneg p) hC) hq' hd
      simpa only [upBound, ite_eq_right hp1] using hu

end TruthMines.Core.Analysis.MetricMomentExtrapolation

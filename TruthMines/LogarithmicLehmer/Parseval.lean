module

public import Mathlib.NumberTheory.MahlerMeasure
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.LinearCombination

/-!
# Finite Parseval estimates and disjoint shifts
-/

@[expose] public noncomputable section

namespace TruthMines.LogarithmicLehmer

open scoped Classical ComplexConjugate
open Finset Polynomial

open Real

def squares (P : ℂ[X]) := ∑ i ∈ P.support, ‖P.coeff i‖ ^ 2

theorem squares_nonneg (P : ℂ[X]) : 0 ≤ squares P := sum_nonneg fun _ _ => sq_nonneg _

variable {P Q : ℂ[X]}

theorem extend {s : Finset ℕ} (hs : P.support ⊆ s) :
    squares P = ∑ i ∈ s, ‖P.coeff i‖ ^ 2 := by
  apply sum_subset hs
  intro i _ hi
  simp [notMem_support_iff.mp hi]

theorem prefix_sq (P : ℂ[X]) (N : ℕ) :
    ∑ i ∈ range N, ‖P.coeff i‖ ^ 2 ≤ squares P := by
  rw [extend (subset_union_left (s₂ := range N))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => sq_nonneg _)

theorem squares_mono (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ ‖Q.eval z‖) :
    squares P ≤ squares Q := by
  rw [squares,squares,sum_sq_norm_coeff_eq_circleAverage,sum_sq_norm_coeff_eq_circleAverage]
  apply circleAverage_mono
  · exact ContinuousOn.circleIntegrable zero_le_one ((P.continuous.norm.pow 2).continuousOn)
  · exact ContinuousOn.circleIntegrable zero_le_one ((Q.continuous.norm.pow 2).continuousOn)
  · intro z hz
    exact pow_le_pow_left₀ (norm_nonneg _) (h z (by simpa [Metric.mem_sphere] using hz)) _

theorem separated {D : ℕ} (h : P.natDegree < D) (c : ℂ) :
    squares (P + C c * X^D * Q) = squares P + ‖c‖^2 * squares Q := by
  let R := C c * X^D * Q
  have he : squares R = ‖c‖^2 * squares Q := by
    rw [squares,squares,sum_sq_norm_coeff_eq_circleAverage,sum_sq_norm_coeff_eq_circleAverage]
    change _ = ‖c‖^2 • circleAverage (fun z => ‖Q.eval z‖ ^ 2) 0 1
    rw [← circleAverage_smul]
    apply circleAverage_congr_sphere
    intro z hz
    have hu : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
    simp [R,norm_pow,hu,mul_pow]
  rw [← he]
  change squares (P+R) = squares P + squares R
  rw [extend support_add,extend (show P.support ⊆ P.support ∪ R.support from subset_union_left),
    extend (show R.support ⊆ P.support ∪ R.support from subset_union_right),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_add]
  by_cases hi : D ≤ i
  · simp [coeff_eq_zero_of_natDegree_lt (h.trans_le hi)]
  · have hf : R.coeff i = 0 := by
      rw [show R = C c * (X^D * Q) by rw [← mul_assoc],coeff_C_mul,coeff_X_pow_mul',
        ite_eq_right hi,mul_zero]
    simp [hf]

end TruthMines.LogarithmicLehmer

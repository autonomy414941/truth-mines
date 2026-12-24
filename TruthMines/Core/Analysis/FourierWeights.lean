module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import TruthMines.Core.Analysis.FiniteProductSum

/-! # Summable integer Fourier weights

One common inverse-square weight for Fourier series on finite-dimensional
tori, in both the smooth complex-torus and Schwartz cut reconstructions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.Analysis

/-- Reciprocal square of one plus the absolute integer frequency. -/
def integerFourierWeight (n : ℤ) : ℝ := 1 / (1 + (n.natAbs : ℝ))^2

theorem integerFourierWeight_eq_abs (n : ℤ) :
    integerFourierWeight n = ((1+|(n:ℝ)|)^2)⁻¹ := by
  simp only [integerFourierWeight, Nat.cast_natAbs, Int.cast_abs, one_div]

theorem integerFourierWeight_nonneg (n : ℤ) : 0 ≤ integerFourierWeight n := by
  unfold integerFourierWeight
  positivity

/-- The one-dimensional Fourier majorant is summable on the integers. -/
theorem summable_integerFourierWeight : Summable integerFourierWeight := by
  have h : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide))
  apply summable_int_iff_summable_nat_and_neg.2
  constructor <;> simpa only [integerFourierWeight, Int.natAbs_natCast, Int.natAbs_neg, add_comm (1 : ℝ)] using
    (show Summable (fun n : ℕ => 1 / (1 + (n : ℝ))^2) by
      simpa only [add_comm (1 : ℝ)] using h)

/-- Finite product Fourier majorants use the general absolute Fubini theorem. -/
theorem summable_integerFourierWeight_prod (ι : Type*) [Fintype ι] :
    Summable (fun m : ι → ℤ => ∏ i, integerFourierWeight (m i)) := by
  have hn : Summable (fun n => ‖integerFourierWeight n‖) :=
    summable_integerFourierWeight.congr (fun n => (Real.norm_of_nonneg (integerFourierWeight_nonneg n)).symm)
  exact (summable_norm_prod_and_tsum (fun _ : ι => integerFourierWeight) (fun _ => hn)).1.of_norm

end TruthMines.Core.Analysis

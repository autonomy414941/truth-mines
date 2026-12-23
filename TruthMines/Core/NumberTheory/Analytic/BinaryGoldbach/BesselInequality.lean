module

public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.MinorArcs

/-!
# Bessel's inequality for Fourier coefficients on a period

`sum_norm_integral_mul_fourierChar_sq_le` bounds the mean square of the Fourier coefficients of a
bounded measurable function on `(0, 1]`, by Mathlib's Parseval identity. The circle method applies
it to a power of an exponential sum restricted to the minor arcs, which is not continuous.
-/

@[expose] public section

open Finset MeasureTheory
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

/-- **Bessel's inequality on a period**: for a bounded measurable function `g`, the squares of the
Fourier coefficients `∫₀¹ g(α) e(-n α) dα` over any finite set of integers add up to at most
`∫₀¹ |g|²`. -/
theorem sum_norm_integral_mul_fourierChar_sq_le {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 1))) {B : ℝ}
    (hB : ∀ α, ‖g α‖ ≤ B) (F : Finset ℤ) :
    ∑ n ∈ F, ‖∫ α in Set.Ioc 0 1, g α * (𝐞 (-(α * n)) : ℂ)‖ ^ 2 ≤
      ∫ α in Set.Ioc 0 1, ‖g α‖ ^ 2 := by
  have h1 := hasSum_sq_fourierCoeffOn zero_lt_one
    (MemLp.of_bound (p := 2) hg B (Filter.Eventually.of_forall hB))
  rw [sub_zero, inv_one, one_smul, intervalIntegral.integral_of_le zero_le_one] at h1
  refine le_trans (le_of_eq (sum_congr rfl fun n _ ↦ ?_))
    (sum_le_hasSum F (fun _ _ ↦ by positivity) h1)
  rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le zero_le_one, sub_zero, div_one,
    one_smul]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, fourier_coe_apply, Real.fourierChar_apply]
  congr 2
  push_cast
  ring

end TruthMines.Core.NumberTheory.Analytic

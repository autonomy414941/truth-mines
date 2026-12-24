module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Real shifted Gaussian integrability, shared by kinetic densities and complex tube Fourier analysis. -/

@[expose] public section
set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace TruthMines.Core.Analysis.GaussianIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_exp_neg_mul_norm_sub_sq {β : ℝ} (hβ : 0 < β) (u : E) :
    Integrable fun v : E => Real.exp (-β * ‖v - u‖ ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (β : ℂ)) (by simpa using hβ) 0 0).re
  refine (h.comp_sub_right u).congr (ae_of_all _ fun v => ?_)
  simp only [zero_mul, add_zero]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  rfl

end TruthMines.Core.Analysis.GaussianIntegral

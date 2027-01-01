/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Convex.Integral

/-! Exponential tilting of a finite independent product, via its actual rectangle measures. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Finset

namespace TruthMines.Results.YangMills4DMassGap.BesselEnergy

variable {ι X : Type} [Fintype ι] [MeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem integral_exp_sum (f : X → ℝ) :
    (∫ u : ι → X,Real.exp (∑ i,f (u i)) ∂Measure.pi (fun _ => μ)) =
      (∫ x,Real.exp (f x) ∂μ)^Fintype.card ι := by
  simp_rw [Real.exp_sum]
  exact integral_fintype_prod_eq_pow (ι := ι) (μ := μ) (fun x => Real.exp (f x))

theorem pi_tilted_eq (f : X → ℝ) (hf : Integrable (fun x => Real.exp (f x)) μ) :
    Measure.pi (fun _ : ι => μ.tilted f) =
      (Measure.pi (fun _ : ι => μ)).tilted (fun u => ∑ i,f (u i)) := by
  classical
  let : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hf
  apply Measure.pi_eq
  intro S hS
  rw [tilted_apply_eq_ofReal_integral' _ (MeasurableSet.univ_pi hS)]
  rw [integral_div, integral_exp_sum (ι := ι) μ, Measure.restrict_pi_pi]
  simp_rw [Real.exp_sum, tilted_apply_eq_ofReal_integral' f (hS _), integral_div]
  rw [integral_fintype_prod_eq_prod (fun _ x => Real.exp (f x)), ← Finset.card_univ (α := ι), ← prod_const, ← prod_div_distrib]
  · rw [ENNReal.ofReal_prod_of_nonneg]
    intro i hi
    exact div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)
      (integral_nonneg fun _ => (Real.exp_pos _).le)

end TruthMines.Results.YangMills4DMassGap.BesselEnergy

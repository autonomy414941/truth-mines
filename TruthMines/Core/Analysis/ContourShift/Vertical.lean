/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.ContourShift
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Vertical line shifts for holomorphic integrals with decaying ends -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Analysis.ContourShift

open Complex Filter MeasureTheory Set
open scoped Topology
noncomputable section

/-- Vertical-strip formulation of `TruthMines.Core.Analysis.ContourShift.horizontal_contour_shift`
shifting `Re(w) = 0` (`w = I * t`) to `Re(w) = σ₁` (`w = σ₁ + I * t`) for `0 ≤ σ₁`. -/
theorem vertical_contour_shift (g : ℂ → ℂ) {σ₁ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (hg : DifferentiableOn ℂ g {w : ℂ | w.re ∈ Set.Icc 0 σ₁})
    (h0 : Integrable (fun t : ℝ => g (I * (t : ℂ))))
    (h1 : Integrable (fun t : ℝ => g ((σ₁ : ℂ) + I * (t : ℂ))))
    (M : ℝ → ℝ)
    (hM : ∀ t σ : ℝ, σ ∈ Set.Icc 0 σ₁ → ‖g ((σ : ℂ) + I * (t : ℂ))‖ ≤ M t)
    (hpos : Tendsto M atTop (𝓝 0)) (hneg : Tendsto M atBot (𝓝 0)) :
    (∫ t : ℝ, g (I * (t : ℂ))) = ∫ t : ℝ, g ((σ₁ : ℂ) + I * (t : ℂ)) := by
  let f : ℂ → ℂ := fun z => g (-I * z)
  have hf : DifferentiableOn ℂ f {z : ℂ | z.im ∈ Set.Icc 0 σ₁} := by
    refine hg.comp (differentiable_id.const_mul (-I)).differentiableOn ?_
    intro z hz
    change (-I * z).re ∈ Set.Icc 0 σ₁
    simpa using hz
  have hf0_eq : (fun t : ℝ => f (t : ℂ)) = fun t : ℝ => g (I * ((-t : ℝ) : ℂ)) := by
    funext t; dsimp [f]; congr 1; push_cast; ring
  have hf1_eq : (fun t : ℝ => f ((t : ℂ) + (σ₁ : ℂ) * I)) =
      fun t : ℝ => g ((σ₁ : ℂ) + I * ((-t : ℝ) : ℂ)) := by
    funext t; dsimp [f]; congr 1; push_cast
    calc -I * ((t : ℂ) + (σ₁ : ℂ) * I) = -(σ₁ : ℂ) * (I ^ 2) - I * (t : ℂ) := by ring
      _ = (σ₁ : ℂ) + I * -(t : ℂ) := by rw [I_sq]; ring
  have hf0 : Integrable (fun t : ℝ => f (t : ℂ)) := by
    rw [hf0_eq]; exact h0.comp_neg
  have hf1 : Integrable (fun t : ℝ => f ((t : ℂ) + (σ₁ : ℂ) * I)) := by
    rw [hf1_eq]; exact h1.comp_neg
  let M' : ℝ → ℝ := fun t => M (-t)
  have hM' : ∀ t v : ℝ, v ∈ Set.Icc 0 σ₁ → ‖f ((t : ℂ) + (v : ℂ) * I)‖ ≤ M' t := by
    intro t v hv
    have heq : -I * ((t : ℂ) + (v : ℂ) * I) = (v : ℂ) + I * ((-t : ℝ) : ℂ) := by
      push_cast
      calc -I * ((t : ℂ) + (v : ℂ) * I) = -(v : ℂ) * (I ^ 2) - I * (t : ℂ) := by ring
        _ = (v : ℂ) + I * -(t : ℂ) := by rw [I_sq]; ring
    dsimp [f, M']
    rw [heq]
    exact hM (-t) v hv
  have hsh := TruthMines.Core.Analysis.ContourShift.horizontal_contour_shift
    f hσ₁ hf hf0 hf1 M' hM'
    (hneg.comp tendsto_neg_atTop_atBot) (hpos.comp tendsto_neg_atBot_atTop)
  have hint0 : (∫ t : ℝ, f (t : ℂ)) = ∫ t : ℝ, g (I * (t : ℂ)) := by
    rw [hf0_eq]; exact integral_neg_eq_self (fun t : ℝ => g (I * (t : ℂ))) volume
  have hint1 : (∫ t : ℝ, f ((t : ℂ) + (σ₁ : ℂ) * I)) =
      ∫ t : ℝ, g ((σ₁ : ℂ) + I * (t : ℂ)) := by
    rw [hf1_eq]; exact integral_neg_eq_self (fun t : ℝ => g ((σ₁ : ℂ) + I * (t : ℂ))) volume
  rwa [hint0, hint1] at hsh

end TruthMines.Core.Analysis.ContourShift

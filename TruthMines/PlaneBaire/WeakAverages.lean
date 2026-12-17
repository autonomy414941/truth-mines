module

public import Mathlib.MeasureTheory.Integral.Prod

public section

open Set Filter MeasureTheory

namespace TruthMines.PlaneBaire

variable {E : Type*} [MeasurableSpace E] [Add E]
variable {ι : Type*}

/-- The mass of a label on the translated finite displacement measure. -/
noncomputable def arcAverage (ν : Measure E) (c : E → ι) (i : ι) (x : E) : ℝ :=
  ∫ u, (c ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) (x + u) ∂ν

theorem arcAverage_nonneg (ν : Measure E) (c : E → ι) (i : ι) (x : E) :
    0 ≤ arcAverage ν c i x := by
  unfold arcAverage
  apply integral_nonneg
  intro u
  classical
  by_cases h : x + u ∈ c ⁻¹' {i}
  · simp [h]
  · simp [h]

/-- The product-measure properness condition rules out a positive average
of a vertex's own colour under every absolutely continuous restriction. -/
theorem ae_arcAverage_zero_of_weak_proper
    (m μ ν : Measure E) [SFinite μ] (c : E → ι) (i : ι)
    (hν : ν ≪ μ) (hp : ∀ᵐ z ∂m.prod μ, c z.1 ≠ c (z.1 + z.2)) :
    ∀ᵐ x ∂m, c x = i → arcAverage ν c i x = 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with x hx hxi
  unfold arcAverage
  calc
    _ = ∫ _ : E, (0 : ℝ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hx.filter_mono hν.ae_le] with u hu
      apply indicator_of_notMem
      intro hu'
      exact hu (hxi.trans hu'.symm)
    _ = 0 := integral_zero _ _

end TruthMines.PlaneBaire

module
public import Scratch15.LayerDefect

/-! Negative tails of a selected chain sequence, with no dependence of the
reference quantiles on the larger widths. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology MeasureTheory

namespace Projection.LayerShift

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g e : ℕ → X → ℝ} {k : ℕ → ℝ}

/-- A transport principle for an unbounded sequence of shifts.
The good-tail hypothesis is imposed only on f. -/
theorem growing_width (hf : ∀ n, Integrable (f n) μ)
    (hg : ∀ n, Integrable (g n) μ)
    (he : ∀ n, Integrable (e n) μ)
    (hp : ∀ n, 0 ≤ᵐ[μ] e n)
    (h : ∀ n, ∀ᵐ x ∂μ, f n x - e n x ≤ g n x)
    (ha : Tendsto (fun n => tail μ (f n) (k n)) atTop (𝓝 0))
    (hb : Tendsto (fun n => ∫ x, e n x ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => tail μ (g n) (k n)) atTop (𝓝 0) := by
  have hb' := ha.add hb
  rw [add_zero] at hb'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb' ?_ ?_
  · intro n
    exact integral_nonneg fun _ => le_max_right _ _
  · exact fun n => (tail_transfer (hf n) (hg n) (he n) (hp n) (h n) (k n)).2

/-- A finite grid of age and time increments pays for the reference
first-moment change up to the integrated edge error. -/
theorem grid {ι : Type*} (I : Finset ι) (a b c r m e : ι → ℝ) (D : ℝ)
    (h : ∀ i ∈ I, m i * (D*r i - e i) ≤ b i - a i)
    (u v n : ℝ) (ha : ∑ i ∈ I, a i = u) (hb : ∑ i ∈ I, b i = v)
    (hc : ∀ i ∈ I, c i = m i * r i)
    (hn : ∑ i ∈ I, c i = n) :
    D*n - ∑ i ∈ I, m i * e i ≤ v-u := by
  have ht := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, ha, hb] at ht
  refine le_trans (le_of_eq ?_) ht
  rw [← hn, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hc i hi]
  ring

/-- No uniformity in the number of grid steps is needed. -/
theorem all_grids {x y : ℝ} (h : ∀ ε : ℝ, 0 < ε → x - ε ≤ y) : x ≤ y := by
  by_contra! hn
  linarith [h ((x-y)/2) (by linarith)]

end Projection.LayerShift

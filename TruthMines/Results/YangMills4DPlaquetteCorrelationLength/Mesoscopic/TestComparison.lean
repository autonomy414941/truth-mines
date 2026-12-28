module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.QuadraticTests

/-!
# Integrating the quadratic test estimate

Only second moments of the comparison field and of the differences
are required. All sums are over the same finite observation list.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ι → ℝ}
    {F : (ι → ℝ) → ℝ}

private theorem test_integrable (h : QuadraticTest F) (hm : Measurable Y)
    (hy : ∀ i, Integrable (fun ω => (Y ω i) ^ 2) P) :
    Integrable (fun ω => F (Y ω)) P := by
  refine ((integrable_const |F 0|).add (integrable_finsetSum Finset.univ fun i _ =>
    (integrable_const (1 : ℝ)).add (hy i))).mono'
      (h.continuous.measurable.comp hm).aestronglyMeasurable ?_
  filter_upwards with ω
  have hl := h.bound (Y ω) 0 1 zero_lt_one le_rfl
  simp only [Pi.zero_apply, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero, mul_one, div_one] at hl
  simp only [Real.norm_eq_abs, Pi.add_apply]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hl).1, (abs_le.mp hl).2, le_abs_self (F 0),
    neg_le_abs (F 0)]

theorem integral_test_le (h : QuadraticTest F) (hm : Measurable X) (hn : Measurable Y)
    (hy : ∀ i, Integrable (fun ω => (Y ω i) ^ 2) P)
    (hd : ∀ i, Integrable (fun ω => (X ω i - Y ω i) ^ 2) P)
    {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) :
    |(∫ ω, F (X ω) ∂P) - (∫ ω, F (Y ω) ∂P)| ≤
      ∑ i, (s * (1 + ∫ ω, (Y ω i) ^ 2 ∂P) + (∫ ω, (X ω i - Y ω i) ^ 2 ∂P) / s) := by
  let f := fun i ω => s * (1 + (Y ω i) ^ 2) + (X ω i - Y ω i) ^ 2 / s
  have hi (i : ι) : Integrable (f i) P :=
    (((integrable_const _).add (hy i)).const_mul _).add ((hd i).div_const _)
  have hg := integrable_finsetSum Finset.univ fun i _ => hi i
  have hf : Integrable (fun ω => F (X ω) - F (Y ω)) P := by
    refine hg.mono' ((h.continuous.measurable.comp hm).sub
      (h.continuous.measurable.comp hn)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact h.bound _ _ s hs h1
  have hfy := test_integrable h hn hy
  have hfx : Integrable (fun ω => F (X ω)) P := by
    simpa only [Pi.add_def, sub_add_cancel] using hf.add hfy
  rw [← integral_sub hfx hfy]
  refine abs_integral_le_integral_abs.trans ((integral_mono hf.abs hg
    (fun ω => h.bound (X ω) (Y ω) s hs h1)).trans_eq ?_)
  rw [integral_finsetSum Finset.univ fun i _ => hi i]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  have hh : Integrable (fun ω => 1 + (Y ω i) ^ 2) P := (integrable_const _).add (hy i)
  rw [integral_add (hh.const_mul _) ((hd i).div_const _),
    integral_const_mul, integral_add (integrable_const _) (hy i), integral_div]
  simp

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

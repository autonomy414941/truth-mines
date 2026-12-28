module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.MeanSquare
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.TestComparison

/-!
# Projecting the coupled energies

A contraction in Euclidean norm can combine an arbitrary number of
energies into a small number of output coordinates. Its action on the
Gaussian second moments is left explicit for the subsequent averaging
argument.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

variable {ι κ Ω : Type} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : (ι → ℝ) → κ → ℝ}
    {X Y : Ω → ι → ℝ}

/-- A continuous contraction for the sum of squared increments. -/
structure Contraction (T : (ι → ℝ) → κ → ℝ) : Prop where
  continuous : Continuous T
  cost : ∀ x y, ∑ j, (T x j - T y j) ^ 2 ≤ ∑ i, (x i - y i) ^ 2

omit [IsProbabilityMeasure P] in
private theorem squared_dominated {f : Ω → κ → ℝ} (hm : Measurable f) (j : κ)
    {g : Ω → ℝ} (hg : Integrable g P) (h : ∀ ω, ∑ a, (f ω a) ^ 2 ≤ g ω) :
    Integrable (fun ω => (f ω j) ^ 2) P := by
  refine hg.mono' (((measurable_pi_apply j).comp hm).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (Finset.single_le_sum (f := fun a => (f ω a) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (h ω)

theorem Contraction.square (h : Contraction T) (hm : Measurable Y)
    (hy : ∀ i, Integrable (fun ω => (Y ω i) ^ 2) P) (j : κ) :
    Integrable (fun ω => (T (Y ω) j) ^ 2) P := by
  have hi : Integrable (fun ω => (T (Y ω) j - T 0 j) ^ 2) P := by
    apply squared_dominated (f := fun ω => T (Y ω) - T 0)
      ((h.continuous.measurable.comp hm).sub measurable_const) j
      (integrable_finsetSum Finset.univ fun i _ => hy i)
    intro ω
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using h.cost (Y ω) 0
  have hm' := (measurable_pi_apply j).comp (h.continuous.measurable.comp hm)
  refine ((hi.const_mul 2).add (integrable_const (2 * (T 0 j) ^ 2))).mono'
    (hm'.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change (T (Y ω) j) ^ 2 ≤ 2 * (T (Y ω) j - T 0 j) ^ 2 + 2 * (T 0 j) ^ 2
  linarith only [sq_nonneg (T (Y ω) j - 2 * T 0 j)]

omit [IsProbabilityMeasure P] in
theorem Contraction.discrepancy (h : Contraction T) (hm : Measurable X) (hn : Measurable Y)
    (hd : ∀ i, Integrable (fun ω => (X ω i - Y ω i) ^ 2) P) :
    let d := fun j ω => (T (X ω) j - T (Y ω) j) ^ 2
    (∀ j, Integrable (d j) P) ∧ (∑ j, ∫ ω, d j ω ∂P) ≤
      ∑ i, ∫ ω, (X ω i - Y ω i) ^ 2 ∂P := by
  intro d
  have hg := integrable_finsetSum Finset.univ fun i _ => hd i
  have hi (j : κ) : Integrable (d j) P := squared_dominated (f := fun ω => T (X ω) - T (Y ω))
    ((h.continuous.measurable.comp hm).sub (h.continuous.measurable.comp hn)) j hg
    fun ω => h.cost (X ω) (Y ω)
  refine ⟨hi, ?_⟩
  rw [← integral_finsetSum Finset.univ fun j _ => hi j,
    ← integral_finsetSum Finset.univ fun i _ => hd i]
  exact integral_mono (integrable_finsetSum Finset.univ fun j _ => hi j) hg
    (fun ω => h.cost (X ω) (Y ω))

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

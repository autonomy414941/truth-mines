module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Native measurable two-colour regions

A measurable colouring is an actual real L¹ function, taking only the
values zero and one almost everywhere. Thus the metric is the
Euclidean symmetric-difference area when the measure is Lebesgue
measure restricted to the rectangle. This construction does not yet
define or assert properties of the weighted interface perimeter.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

variable {α : Type*} [MeasurableSpace α]

/-- Two-colour measurable functions, modulo the native L¹ almost
everywhere equality. -/
abbrev Coloring (μ : Measure α) :=
  {f : Lp ℝ 1 μ // ∀ᵐ x ∂μ, f x = 0 ∨ f x = 1}

/-- The area measure on the actual closed planar rectangle. -/
def rectangleMeasure (L : ℝ) : Measure (ℝ × ℝ) :=
  volume.restrict (Icc (-L) L ×ˢ Icc (0 : ℝ) Real.pi)

instance rectangleMeasure_isFinite (L : ℝ) : IsFiniteMeasure (rectangleMeasure L) where
  measure_univ_lt_top := by
    rw [rectangleMeasure, Measure.restrict_apply_univ]
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top

/-- The native L¹ colouring condition is closed, since every convergent
L¹ sequence admits a subsequence converging pointwise almost everywhere. -/
theorem isClosed_coloring (μ : Measure α) :
    IsClosed {f : Lp ℝ 1 μ | ∀ᵐ x ∂μ, f x = 0 ∨ f x = 1} := by
  apply IsSeqClosed.isClosed
  intro f g hf hg
  obtain ⟨σ, _, hσ⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ, ∀ n, f (σ n) x = 0 ∨ f (σ n) x = 1 :=
    ae_all_iff.mpr fun n ↦ hf (σ n)
  filter_upwards [hσ, hall] with x hx hcol
  have hclosed : IsClosed ({0,1} : Set ℝ) := (Set.finite_singleton (1 : ℝ)).insert 0 |>.isClosed
  have hmem : g x ∈ ({0,1} : Set ℝ) :=
    hclosed.mem_of_tendsto hx (Eventually.of_forall fun n ↦ by simpa using hcol n)
  simpa using hmem

instance coloringComplete (μ : Measure α) : CompleteSpace (Coloring μ) :=
  (isClosed_coloring μ).isComplete.completeSpace_coe

variable (μ : Measure α) [IsFiniteMeasure μ]

/-- The actual L¹ indicator of a measurable colour-1 region. -/
def ofRegion (s : Set α) (hs : MeasurableSet s) : Coloring μ := by
  refine ⟨indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ), ?_⟩
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := measure_ne_top μ s)
      (c := (1:ℝ))] with x hx
  by_cases h : x ∈ s <;> simp [hx, h]

/-- Every native colouring is represented by an actual measurable
region, without imposing a regularity assumption on its boundary. -/
theorem exists_region (f : Coloring μ) :
    ∃ (s : Set α) (hs : MeasurableSet s), ofRegion μ s hs = f := by
  let h := Lp.aestronglyMeasurable f.val
  let s := {x : α | h.mk f.val x = 1}
  have hs : MeasurableSet s := h.measurable_mk (measurableSet_singleton 1)
  refine ⟨s,hs,Subtype.ext ?_⟩
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := measure_ne_top μ s)
      (c := (1:ℝ)), h.ae_eq_mk, f.property] with x hI hx hcol
  change indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ) x = f.val x
  rw [hI]
  rcases hcol with h0 | h1
  · have hn : x ∉ s := by simp [s, ← hx, h0]
    simp [hn, h0]
  · have hn : x ∈ s := by simp [s, ← hx, h1]
    simp [hn, h1]

/-- Equality of colourings is exactly equality of their regions almost
everywhere. -/
theorem ofRegion_eq_iff (s t : Set α) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ofRegion μ s hs = ofRegion μ t ht ↔ s =ᵐ[μ] t := by
  rw [Subtype.ext_iff]
  exact indicatorConstLp_inj (p := 1) hs (measure_ne_top μ s) ht (measure_ne_top μ t)
    (one_ne_zero : (1:ℝ) ≠ 0)

/-- The inherited L¹ metric is precisely the measure of symmetric
difference. For `rectangleMeasure` this is unweighted Euclidean area
as in the separator metric, not weighted interface length. -/
theorem dist_ofRegion (s t : Set α) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    dist (ofRegion μ s hs) (ofRegion μ t ht) = (μ (s ∆ t)).toReal := by
  change dist (indicatorConstLp 1 hs (measure_ne_top μ s) (1:ℝ))
    (indicatorConstLp 1 ht (measure_ne_top μ t) (1:ℝ)) = _
  rw [dist_indicatorConstLp_eq_norm, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  simp [measureReal_def]

end TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorTranslatedGrid
public import Mathlib.Topology.Path
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Closure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual cell replacement and straight sweeps

All paths are paths of actual measurable colourings in the original
Euclidean symmetric-difference metric. During a sweep only the
current rectangle is changed. The movement of the cut gives a
quantitative L¹ Lipschitz bound.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set Filter Classical
open scoped ENNReal BigOperators symmDiff Topology
noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

variable {α : Type*}

/-- Replace the old region E by F exactly inside the cell C. -/
def patchRegion (E F C : Set α) : Set α :=
  (E \ C) ∪ (F ∩ C)

theorem measurableSet_patchRegion [MeasurableSpace α] {E F C : Set α}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hC : MeasurableSet C) :
    MeasurableSet (patchRegion E F C) :=
  (hE.diff hC).union (hF.inter hC)

theorem patchRegion_empty (E F : Set α) : patchRegion E F ∅ = E := by
  simp [patchRegion]

theorem patchRegion_twice (E F G C : Set α) :
    patchRegion (patchRegion E F C) G C = patchRegion E G C := by
  ext x
  by_cases hx : x ∈ C <;> simp [patchRegion,hx]

/-- Exact change of the old colour after completed cell replacement. -/
theorem symmDiff_patchRegion (E F C : Set α) :
    E ∆ patchRegion E F C = (E ∆ F) ∩ C := by
  ext x
  by_cases hE : x ∈ E <;> by_cases hF : x ∈ F <;> by_cases hC : x ∈ C <;>
    simp [patchRegion,Set.mem_symmDiff,hE,hF,hC]

/-- A change of the patching cell can change colour only in the
symmetric difference of the two cells. -/
theorem patchRegion_symmDiff_subset (E F C D : Set α) :
    patchRegion E F C ∆ patchRegion E F D ⊆ C ∆ D := by
  intro x hx
  by_cases hC : x ∈ C <;> by_cases hD : x ∈ D
  · simp [patchRegion,Set.mem_symmDiff,hC,hD] at hx
  · simp [Set.mem_symmDiff,hC,hD]
  · simp [Set.mem_symmDiff,hC,hD]
  · simp [patchRegion,Set.mem_symmDiff,hC,hD] at hx

/-- Frontier localization for true patching: outside the cell
frontier each new frontier point belongs to the corresponding old
frontier. This is a set inclusion, before any length accounting. -/
theorem frontier_patchRegion_subset [TopologicalSpace α] (E F C : Set α) :
    frontier (patchRegion E F C) ⊆
      (frontier E ∩ closure Cᶜ) ∪ (frontier F ∩ closure C) ∪ frontier C := by
  intro x hx
  change x ∈ frontier ((E ∩ Cᶜ) ∪ (F ∩ C)) at hx
  rcases frontier_union_subset (E ∩ Cᶜ) (F ∩ C) hx with h | h
  · rcases frontier_inter_subset E Cᶜ h.1 with h' | h'
    · exact Or.inl (Or.inl h')
    · exact Or.inr (by simpa using h'.2)
  · rcases frontier_inter_subset F C h.2 with h' | h'
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'.2

/-- Completed replacement of any collection of cells has distance
from E at most the original endpoint distance. -/
theorem patchRegion_dist_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (E F C : Set α) (hE : MeasurableSet E) (hF : MeasurableSet F) (hC : MeasurableSet C) :
    dist (ofRegion μ E hE) (ofRegion μ (patchRegion E F C) (measurableSet_patchRegion hE hF hC)) ≤
      dist (ofRegion μ E hE) (ofRegion μ F hF) := by
  rw [dist_ofRegion,dist_ofRegion,symmDiff_patchRegion]
  exact measureReal_mono inter_subset_left

/-- Any coordinate rectangle has at most its ordinary Euclidean
area under the original restricted rectangle measure. -/
theorem rectangleMeasure_box_le (L a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    (rectangleMeasure L).real (Icc a b ×ˢ Icc c d) ≤ (b-a)*(d-c) := by
  let C : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  have hCm : MeasurableSet C := measurableSet_Icc.prod measurableSet_Icc
  rw [measureReal_def,rectangleMeasure,Measure.restrict_apply hCm]
  calc
    _ ≤ (volume C).toReal := ENNReal.toReal_mono
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne (measure_mono inter_subset_left)
    _ = _ := by
      change (((volume : Measure ℝ).prod volume) (Icc a b ×ˢ Icc c d)).toReal = _
      rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

/-- The moving left part of an actual cell. -/
def sweepCut (C : Set (ℝ × ℝ)) (t : ℝ) : Set (ℝ × ℝ) :=
  C ∩ Prod.fst ⁻¹' Iio t

theorem measurableSet_sweepCut {C : Set (ℝ × ℝ)} (hC : MeasurableSet C) (t : ℝ) :
    MeasurableSet (sweepCut C t) :=
  hC.inter (measurableSet_Iio.preimage measurable_fst)

/-- The actual colouring after replacing the swept part of a cell. -/
def sweepColor (L : ℝ) (E F C : Set (ℝ × ℝ)) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hC : MeasurableSet C) (t : ℝ) : Coloring (rectangleMeasure L) :=
  ofRegion (rectangleMeasure L) (patchRegion E F (sweepCut C t))
    (measurableSet_patchRegion hE hF (measurableSet_sweepCut hC t))

private theorem sweep_diff_subset_box (a b c d s t : ℝ) (hst : s ≤ t) :
    sweepCut (Icc a b ×ˢ Icc c d) s ∆ sweepCut (Icc a b ×ˢ Icc c d) t
      ⊆ Icc s t ×ˢ Icc c d := by
  intro z hz
  rcases Set.mem_symmDiff.mp hz with ⟨hs,hn⟩ | ⟨ht,hn⟩
  · exact (hn ⟨hs.1,lt_of_lt_of_le hs.2 hst⟩).elim
  · have hn' : ¬ z.1 < s := fun h ↦ hn ⟨ht.1,h⟩
    exact ⟨⟨le_of_not_gt hn',le_of_lt ht.2⟩,ht.1.2⟩

/-- Actual L¹ Lipschitz estimate for a moving straight cut. -/
theorem sweepColor_dist_le (L a b c d : ℝ) (hcd : c ≤ d)
    (E F : Set (ℝ × ℝ)) (hE : MeasurableSet E) (hF : MeasurableSet F) (s t : ℝ) :
    dist (sweepColor L E F (Icc a b ×ˢ Icc c d) hE hF (measurableSet_Icc.prod measurableSet_Icc) s)
      (sweepColor L E F (Icc a b ×ˢ Icc c d) hE hF (measurableSet_Icc.prod measurableSet_Icc) t)
      ≤ (d-c)*|s-t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm,abs_sub_comm]
    exact this t s (le_of_not_ge hst)
  unfold sweepColor
  rw [dist_ofRegion,abs_of_nonpos (sub_nonpos.mpr hst)]
  have hsub := (patchRegion_symmDiff_subset E F (sweepCut (Icc a b ×ˢ Icc c d) s)
    (sweepCut (Icc a b ×ˢ Icc c d) t)).trans (sweep_diff_subset_box a b c d s t hst)
  change (rectangleMeasure L).real _ ≤ _
  calc
    _ ≤ (rectangleMeasure L).real (Icc s t ×ˢ Icc c d) := measureReal_mono hsub
    _ ≤ (t-s)*(d-c) := rectangleMeasure_box_le L s t c d hst hcd
    _ = _ := by ring

theorem continuous_sweepColor (L a b c d : ℝ) (hcd : c ≤ d)
    (E F : Set (ℝ × ℝ)) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Continuous (sweepColor L E F (Icc a b ×ˢ Icc c d) hE hF (measurableSet_Icc.prod measurableSet_Icc)) := by
  have hLip : LipschitzWith ⟨d-c,sub_nonneg.mpr hcd⟩
      (sweepColor L E F (Icc a b ×ˢ Icc c d) hE hF (measurableSet_Icc.prod measurableSet_Icc)) :=
    LipschitzWith.of_dist_le_mul fun s t ↦ by
      change _ ≤ (d-c)*dist s t
      rw [Real.dist_eq]
      exact sweepColor_dist_le L a b c d hcd E F hE hF s t
  exact hLip.continuous

/-- Sweeping a cell changes the original region only inside that
cell; the distance is at most its area. -/
theorem sweepColor_dist_start_le (L a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (E F : Set (ℝ × ℝ)) (hE : MeasurableSet E) (hF : MeasurableSet F) (t : ℝ) :
    dist (ofRegion (rectangleMeasure L) E hE)
      (sweepColor L E F (Icc a b ×ˢ Icc c d) hE hF (measurableSet_Icc.prod measurableSet_Icc) t)
      ≤ (b-a)*(d-c) := by
  unfold sweepColor
  rw [dist_ofRegion,symmDiff_patchRegion]
  have hsub : (E ∆ F) ∩ sweepCut (Icc a b ×ˢ Icc c d) t ⊆ Icc a b ×ˢ Icc c d :=
    fun _ hz ↦ hz.2.1
  exact (measureReal_mono hsub).trans (rectangleMeasure_box_le L a b c d hab hcd)

theorem sweepColor_left (L a b c d : ℝ)
    (E F : Set (ℝ × ℝ)) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    sweepColor L E F (Icc a b ×ˢ Icc c d) hE hF (measurableSet_Icc.prod measurableSet_Icc) a =
      ofRegion (rectangleMeasure L) E hE := by
  have he : sweepCut (Icc a b ×ˢ Icc c d) a = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact (not_lt_of_ge hz.1.1.1) hz.2
  apply dist_eq_zero.mp
  unfold sweepColor
  rw [dist_ofRegion,he,patchRegion_empty]
  simp

/-- The final moving slice differs from the completed cell only on
its right edge, which has zero Euclidean area. -/
theorem sweepColor_right (L a b c d : ℝ) (hcd : c ≤ d)
    (E F : Set (ℝ × ℝ)) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    sweepColor L E F (Icc a b ×ˢ Icc c d) hE hF (measurableSet_Icc.prod measurableSet_Icc) b =
      ofRegion (rectangleMeasure L) (patchRegion E F (Icc a b ×ˢ Icc c d))
        (measurableSet_patchRegion hE hF (measurableSet_Icc.prod measurableSet_Icc)) := by
  apply dist_eq_zero.mp
  unfold sweepColor
  rw [dist_ofRegion]
  have hsub : sweepCut (Icc a b ×ˢ Icc c d) b ∆ (Icc a b ×ˢ Icc c d) ⊆
      Icc b b ×ˢ Icc c d := by
    intro z hz
    rcases Set.mem_symmDiff.mp hz with ⟨hs,hn⟩ | ⟨hC,hn⟩
    · exact (hn hs.1).elim
    · have hn' : ¬ z.1 < b := fun h ↦ hn ⟨hC,h⟩
      exact ⟨⟨le_of_not_gt hn',hC.1.2⟩,hC.2⟩
  have hsub' := (patchRegion_symmDiff_subset E F (sweepCut (Icc a b ×ˢ Icc c d) b)
    (Icc a b ×ˢ Icc c d)).trans hsub
  change (rectangleMeasure L).real _ = 0
  apply le_antisymm
  · exact (measureReal_mono hsub').trans (by simpa using rectangleMeasure_box_le L b b c d le_rfl hcd)
  · exact ENNReal.toReal_nonneg

/-- A literal continuous path in the original colour space between
the current region and its completed cell replacement. -/
def cellSweepPath (L a b c d : ℝ) (hcd : c ≤ d)
    (E F : Set (ℝ × ℝ)) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Path (ofRegion (rectangleMeasure L) E hE)
      (ofRegion (rectangleMeasure L) (patchRegion E F (Icc a b ×ˢ Icc c d))
        (measurableSet_patchRegion hE hF (measurableSet_Icc.prod measurableSet_Icc))) where
  toFun t := sweepColor L E F (Icc a b ×ˢ Icc c d) hE hF (measurableSet_Icc.prod measurableSet_Icc)
    (a+(b-a)*(t:ℝ))
  continuous_toFun := (continuous_sweepColor L a b c d hcd E F hE hF).comp
    (continuous_const.add (continuous_const.mul continuous_subtype_val))
  source' := by
    change sweepColor L E F (Icc a b ×ˢ Icc c d) hE hF (measurableSet_Icc.prod measurableSet_Icc)
      (a+(b-a)*0) = _
    rw [mul_zero,add_zero]
    exact sweepColor_left L a b c d E F hE hF
  target' := by
    change sweepColor L E F (Icc a b ×ˢ Icc c d) hE hF (measurableSet_Icc.prod measurableSet_Icc)
      (a+(b-a)*1) = _
    rw [mul_one,show a+(b-a) = b by ring]
    exact sweepColor_right L a b c d hcd E F hE hF

/-- The paper's erase-then-insert implementation: first sweep out
the old colour in the cell, then sweep in the new one. The two actual
paths paste at the cleared colouring, and the endpoint is exactly the
completed cell replacement in the native a.e.-identified space. -/
theorem exists_cellEraseInsertPath (L a b c d : ℝ) (hcd : c ≤ d)
    (E F : Set (ℝ × ℝ)) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Nonempty (Path (ofRegion (rectangleMeasure L) E hE)
      (ofRegion (rectangleMeasure L) (patchRegion E F (Icc a b ×ˢ Icc c d))
        (measurableSet_patchRegion hE hF (measurableSet_Icc.prod measurableSet_Icc)))) := by
  let C : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  let P := cellSweepPath L a b c d hcd E ∅ hE MeasurableSet.empty
  let Q := cellSweepPath L a b c d hcd (patchRegion E ∅ C) F
    (measurableSet_patchRegion hE MeasurableSet.empty (measurableSet_Icc.prod measurableSet_Icc)) hF
  have he : (ofRegion (rectangleMeasure L) (patchRegion (patchRegion E ∅ C) F C)
      (measurableSet_patchRegion
        (measurableSet_patchRegion hE MeasurableSet.empty (measurableSet_Icc.prod measurableSet_Icc))
        hF (measurableSet_Icc.prod measurableSet_Icc))) =
      (ofRegion (rectangleMeasure L) (patchRegion E F C)
        (measurableSet_patchRegion hE hF (measurableSet_Icc.prod measurableSet_Icc))) := by
    apply dist_eq_zero.mp
    rw [dist_ofRegion,patchRegion_twice]
    simp
  exact ⟨he ▸ P.trans Q⟩

/-- If one changes a single current cell after completed replacement
of any previous cells, the distance from the original region is
at most its endpoint distance plus the actual current cell area. -/
theorem sweep_after_patch_distance_le (L a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (E F C G : Set (ℝ × ℝ)) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hC : MeasurableSet C) (hG : MeasurableSet G) (t : ℝ) :
    dist (ofRegion (rectangleMeasure L) E hE)
      (sweepColor L (patchRegion E F C) G (Icc a b ×ˢ Icc c d)
        (measurableSet_patchRegion hE hF hC) hG
        (measurableSet_Icc.prod measurableSet_Icc) t) ≤
      dist (ofRegion (rectangleMeasure L) E hE) (ofRegion (rectangleMeasure L) F hF) + (b-a)*(d-c) := by
  exact (dist_triangle _ (ofRegion (rectangleMeasure L) (patchRegion E F C)
    (measurableSet_patchRegion hE hF hC)) _).trans (add_le_add
      (patchRegion_dist_le (rectangleMeasure L) E F C hE hF hC)
      (sweepColor_dist_start_le L a b c d hab hcd (patchRegion E F C) G
        (measurableSet_patchRegion hE hF hC) hG t))

end TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

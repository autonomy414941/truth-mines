module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorTranslatedCells
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Exact partition of the original weighted interface arc integral

The actual translated closed cells cover the whole rectangle. Their
only overlaps are at internal translated levels. A good grid meets
each supplied C¹ arc in finite coordinate fibres at these levels,
so each arc parameter is in exactly one cell almost everywhere.
Integrating the actual weighted speed gives the exact sum of the
true clipped weighted arc integrals, without an artificial
multiplicity on the exterior sides.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set Filter Classical
open scoped ENNReal BigOperators
noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

namespace SeparatorArc

/-- The original weighted speed integrated over the true parameter
preimage of a cell. -/
def clippedWeightedArcLength (γ : SeparatorArc) (w : ℝ × ℝ → ℝ) (C : Set (ℝ × ℝ)) : ℝ :=
  ∫ t in γ.clip C, w (γ.point t)*γ.speed t

end SeparatorArc

variable {κ ι : Type*}

/-- Exact weighted arc-length splitting for an actual finite family
of closed cells with unique coverage almost everywhere in the arc's
parameter interval. It is the actual weighted integral, not a
substitute scalar cell cost. -/
theorem sum_clippedWeightedArcLength_eq (s : Finset κ) (cells : κ → Set (ℝ × ℝ))
    (hClosed : ∀ j ∈ s, IsClosed (cells j)) (γ : SeparatorArc) (w : ℝ × ℝ → ℝ)
    (hw : IntegrableOn (fun t ↦ w (γ.point t)*γ.speed t) (Icc (0:ℝ) 1))
    (hCount : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc (0:ℝ) 1)),
      (∑ j ∈ s, (cells j).indicator (fun _ ↦ (1:ℝ)) (γ.point t)) = 1) :
    (∑ j ∈ s, γ.clippedWeightedArcLength w (cells j)) = γ.weightedArcLength w := by
  classical
  let I := Icc (0:ℝ) 1
  let μ := (volume : Measure ℝ).restrict I
  let H (t : ℝ) := w (γ.point t)*γ.speed t
  let D (j : κ) := γ.clip (cells j)
  have hI : Integrable H μ := hw
  have hDm (j : κ) (hj : j ∈ s) : MeasurableSet (D j) :=
    (γ.clip_compact (hClosed j hj)).measurableSet
  have hEq (j : κ) (hj : j ∈ s) :
      γ.clippedWeightedArcLength w (cells j) = ∫ t, (D j).indicator H t ∂μ := by
    rw [integral_indicator (hDm j hj)]
    change (∫ t in D j, H t) = ∫ t, H t ∂μ.restrict (D j)
    rw [show μ = (volume : Measure ℝ).restrict I by rfl,
      Measure.restrict_restrict (hDm j hj), inter_eq_left.mpr (γ.clip_subset _)]
  have hInt (j : κ) (hj : j ∈ s) : Integrable ((D j).indicator H) μ := hI.indicator (hDm j hj)
  rw [Finset.sum_congr rfl hEq,← integral_finsetSum s hInt]
  change (∫ t, ∑ j ∈ s, (D j).indicator H t ∂μ) = ∫ t, H t ∂μ
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := I) measurableSet_Icc,hCount] with t ht hc
  have he : (∑ j ∈ s, (D j).indicator H t) =
      (∑ j ∈ s, (cells j).indicator (fun _ ↦ (1:ℝ)) (γ.point t)) * H t := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hmem : γ.point t ∈ cells j
    · have hD : t ∈ D j := ⟨ht,hmem⟩
      simp [hD,hmem]
    · have hD : t ∉ D j := fun h ↦ hmem h.2
      simp [hD,hmem]
  rw [he,hc,one_mul]

private theorem ae_avoid_noncritical_fiber (f v : ℝ → ℝ) (hf : Continuous f)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (v t) (Icc 0 1) t)
    (x : ℝ) (hx : x ∉ criticalValues f v) :
    ∀ᵐ u ∂((volume : Measure ℝ).restrict (Icc (0:ℝ) 1)), f u ≠ x := by
  let S := Icc (0:ℝ) 1 ∩ f ⁻¹' {x}
  have hS : S.Finite := finite_fiber_of_not_mem_criticalValues f v hf hd x hx
  have hnot : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ S :=
    ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hS.measure_zero (volume : Measure ℝ))
  filter_upwards [ae_restrict_of_ae hnot,ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Icc (0:ℝ) 1) measurableSet_Icc] with u hu hI
  exact fun h ↦ hu ⟨hI,h⟩

/-- A true arc contained in the rectangle belongs to exactly one
of the translated closed cells almost everywhere, provided the
internal translated levels are noncritical for its coordinates.
Exterior intervals have no duplicated final cells by construction. -/
theorem ae_translatedCell_count_one (L h tx ty : ℝ) (hL : 0 < L) (hh : 0 < h)
    (hX : tx ∈ Ioo (0:ℝ) h) (hY : ty ∈ Ioo (0:ℝ) h) (γ : SeparatorArc)
    (hInside : ∀ t ∈ Icc (0:ℝ) 1, γ.point t ∈ Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi)
    (hx : ∀ i < translatedInteriorCount (-L) L h tx,
      tx+(-L+(i:ℝ)*h) ∉ criticalValues γ.x γ.dx)
    (hy : ∀ j < translatedInteriorCount 0 Real.pi h ty,
      ty+(0+(j:ℝ)*h) ∉ criticalValues γ.y γ.dy) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc (0:ℝ) 1)),
      (∑ j ∈ translatedCellIndices L h tx ty,
        (translatedCell L h tx ty j).indicator (fun _ ↦ (1:ℝ)) (γ.point t)) = 1 := by
  let μ := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
  have hxAE : ∀ᵐ u ∂μ, ∀ i ∈ Finset.range (translatedInteriorCount (-L) L h tx),
      γ.x u ≠ tx+(-L+(i:ℝ)*h) := by
    apply (eventually_all_finset _).mpr
    intro i hi
    exact ae_avoid_noncritical_fiber γ.x γ.dx γ.continuous_x γ.hasDeriv_x _
      (hx i (Finset.mem_range.mp hi))
  have hyAE : ∀ᵐ u ∂μ, ∀ j ∈ Finset.range (translatedInteriorCount 0 Real.pi h ty),
      γ.y u ≠ ty+(0+(j:ℝ)*h) := by
    apply (eventually_all_finset _).mpr
    intro j hj
    exact ae_avoid_noncritical_fiber γ.y γ.dy γ.continuous_y γ.hasDeriv_y _
      (hy j (Finset.mem_range.mp hj))
  filter_upwards [hxAE,hyAE,ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Icc (0:ℝ) 1) measurableSet_Icc] with t hxt hyt ht
  have hz : γ.point t ∈ gridUnion (translatedCellIndices L h tx ty) (translatedCell L h tx ty) := by
    rw [translatedCell_cover L h tx ty hL hh hX hY]
    exact hInside t ht
  obtain ⟨i,hi,hzi⟩ := Set.mem_iUnion₂.mp hz
  have hUnique (j : ℕ × ℕ) (hj : j ∈ translatedCellIndices L h tx ty) (hne : j ≠ i) :
      γ.point t ∉ translatedCell L h tx ty j := by
    intro hzj
    rcases translatedCell_overlap L h tx ty hL hh hX hY hi hj hne.symm hzi hzj with
      ⟨k,hk,he⟩ | ⟨k,hk,he⟩
    · exact hxt k (Finset.mem_range.mpr hk) he
    · exact hyt k (Finset.mem_range.mpr hk) he
  rw [Finset.sum_eq_single i]
  · simp [hzi]
  · intro j hj hne
    simp [hUnique j hj hne]
  · intro hni
    exact (hni hi).elim

/-- Exact splitting of an actual weighted interface arc along the
true translated closed cells. The full arc is charged exactly once;
good internal lines carry zero parameter measure. -/
theorem translatedCells_weightedArcLength_eq (L h tx ty : ℝ) (hL : 0 < L) (hh : 0 < h)
    (hX : tx ∈ Ioo (0:ℝ) h) (hY : ty ∈ Ioo (0:ℝ) h) (γ : SeparatorArc) (w : ℝ × ℝ → ℝ)
    (hw : Continuous w)
    (hInside : ∀ t ∈ Icc (0:ℝ) 1, γ.point t ∈ Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi)
    (hx : ∀ i < translatedInteriorCount (-L) L h tx,
      tx+(-L+(i:ℝ)*h) ∉ criticalValues γ.x γ.dx)
    (hy : ∀ j < translatedInteriorCount 0 Real.pi h ty,
      ty+(0+(j:ℝ)*h) ∉ criticalValues γ.y γ.dy) :
    (∑ j ∈ translatedCellIndices L h tx ty, γ.clippedWeightedArcLength w (translatedCell L h tx ty j)) =
      γ.weightedArcLength w :=
  sum_clippedWeightedArcLength_eq _ _ (fun j _ ↦ translatedCell_closed L h tx ty j) γ w
    (((hw.comp γ.continuous_point).continuousOn.mul γ.continuousOn_speed).integrableOn_compact isCompact_Icc)
    (ae_translatedCell_count_one L h tx ty hL hh hX hY γ hInside hx hy)

/-- Sum over a finite genuine interface representation: the total
clipped weighted cell cost is exactly the original weighted arc sum.
This theorem uses the supplied actual arcs, not an identification of
their sum with some separately defined perimeter. -/
theorem translatedCells_totalWeightedArcLength_eq (L h tx ty : ℝ) (hL : 0 < L) (hh : 0 < h)
    (hX : tx ∈ Ioo (0:ℝ) h) (hY : ty ∈ Ioo (0:ℝ) h) (s : Finset ι)
    (arcs : ι → SeparatorArc) (w : ℝ × ℝ → ℝ) (hw : Continuous w)
    (hInside : ∀ i ∈ s, ∀ t ∈ Icc (0:ℝ) 1,
      (arcs i).point t ∈ Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi)
    (hx : ∀ i ∈ s, ∀ k < translatedInteriorCount (-L) L h tx,
      tx+(-L+(k:ℝ)*h) ∉ criticalValues (arcs i).x (arcs i).dx)
    (hy : ∀ i ∈ s, ∀ k < translatedInteriorCount 0 Real.pi h ty,
      ty+(0+(k:ℝ)*h) ∉ criticalValues (arcs i).y (arcs i).dy) :
    (∑ j ∈ translatedCellIndices L h tx ty, ∑ i ∈ s,
      (arcs i).clippedWeightedArcLength w (translatedCell L h tx ty j)) =
      ∑ i ∈ s, (arcs i).weightedArcLength w := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi ↦ translatedCells_weightedArcLength_eq L h tx ty hL hh hX hY
    (arcs i) w hw (hInside i hi) (hx i hi) (hy i hi)

/-- A partial geometric arc cost inside a subcell is at most the
full cell cost for a true nonnegative weight. This is the actual
parameter-integral bound needed during the erase or insert stage. -/
theorem clippedWeightedArcLength_mono (γ : SeparatorArc) (w : ℝ × ℝ → ℝ)
    (hw : Continuous w) {C D : Set (ℝ × ℝ)} (hD : IsClosed D) (hCD : C ⊆ D)
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w (γ.point t)) :
    γ.clippedWeightedArcLength w C ≤ γ.clippedWeightedArcLength w D := by
  have hI : IntegrableOn (fun t ↦ w (γ.point t)*γ.speed t) (Icc (0:ℝ) 1) :=
    ((hw.comp γ.continuous_point).continuousOn.mul γ.continuousOn_speed).integrableOn_compact isCompact_Icc
  unfold SeparatorArc.clippedWeightedArcLength
  apply setIntegral_mono_set (hI.mono_set (γ.clip_subset D))
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (γ.clip_compact hD).measurableSet] with t ht
    exact mul_nonneg (hpos t ht.1) (γ.speed_nonneg t)
  · exact Filter.Eventually.of_forall fun t ht ↦ ⟨ht.1,hCD ht.2⟩

/-- One and the same genuine shifted grid both splits every supplied
original weighted arc integral exactly and satisfies the genuine
weighted closure-seam bound. The supplied arcs must cover the
frontiers inside the original rectangle; they may include actual
exterior-side arcs. The conclusion concerns the original arc
integrals, not a substitute definition of the regular perimeter. -/
theorem exists_translated_grid_exact_arc_partition_and_seam_bound
    (L h : ℝ) (hL : 0 < L) (hh : 0 < h)
    (E F : Set (ℝ × ℝ)) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (s : Finset ι) (arcs : ι → SeparatorArc)
    (hcov : rectangleInterfaceFrontiers L E F ⊆ ⋃ i ∈ s, (arcs i).point '' Icc (0:ℝ) 1)
    (hInside : ∀ i ∈ s, ∀ t ∈ Icc (0:ℝ) 1,
      (arcs i).point t ∈ Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi)
    (w : ℝ × ℝ → ℝ) (hw : Continuous w) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi, w z ≤ M) :
    ∃ tx ∈ Ioo (0:ℝ) h, ∃ ty ∈ Ioo (0:ℝ) h,
      (∀ i ∈ s, (∑ j ∈ translatedCellIndices L h tx ty,
        (arcs i).clippedWeightedArcLength w (translatedCell L h tx ty j)) =
          (arcs i).weightedArcLength w) ∧
      translatedTraceSum (weightedVerticalTrace (rectangleClosureDisagreement L E F) w)
          (-L) h (meshCount (2*L) h+1) tx +
      translatedTraceSum (weightedHorizontalTrace (rectangleClosureDisagreement L E F) w)
          0 h (meshCount Real.pi h+1) ty ≤
        4*M * dist (ofRegion (rectangleMeasure L) E hE) (ofRegion (rectangleMeasure L) F hF) / h := by
  let nx := meshCount (2*L) h+1
  let ny := meshCount Real.pi h+1
  let GX (t : ℝ) := ∀ i ∈ Finset.range nx, goodVerticalLevel s arcs (t+(-L+(i:ℝ)*h))
  let GY (t : ℝ) := ∀ j ∈ Finset.range ny, goodHorizontalLevel s arcs (t+(0+(j:ℝ)*h))
  have hGX : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 h)), GX t :=
    ae_good_translated_levels _ (ae_goodVerticalLevel s arcs) (-L) h nx
  have hGY : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 h)), GY t :=
    ae_good_translated_levels _ (ae_goodHorizontalLevel s arcs) 0 h ny
  obtain ⟨tx,htx,ty,hty,hx,hy,_,hb⟩ := exists_translated_grid_weighted_disagreement_le L h hh
    E F hE hF w hw M hM0 hM GX GY hGX hGY
  refine ⟨tx,htx,ty,hty,?_,?_⟩
  · intro i hi
    apply translatedCells_weightedArcLength_eq L h tx ty hL hh htx hty (arcs i) w hw (hInside i hi)
    · intro k hk
      have hk' := translatedInteriorCount_le_gridCount (-L) L h tx hh htx.1.le hk
      have hkr : k ∈ Finset.range nx := Finset.mem_range.mpr
        (by simpa [nx,show L - -L = 2*L by ring] using hk')
      exact hx k hkr i hi
    · intro k hk
      have hk' := translatedInteriorCount_le_gridCount 0 Real.pi h ty hh hty.1.le hk
      have hkr : k ∈ Finset.range ny := Finset.mem_range.mpr (by simpa [ny] using hk')
      exact hy k hkr i hi
  · have hFX (i : ℕ) (hi : i ∈ Finset.range nx) :
        ((fun y : ℝ ↦ (tx+(-L+(i:ℝ)*h),y)) ⁻¹' rectangleInterfaceFrontiers L E F).Finite :=
      finite_vertical_section_of_arc_cover _ s arcs hcov _ (hx i hi)
    have hFY (j : ℕ) (hj : j ∈ Finset.range ny) :
        ((fun x : ℝ ↦ (x,ty+(0+(j:ℝ)*h))) ⁻¹' rectangleInterfaceFrontiers L E F).Finite :=
      finite_horizontal_section_of_arc_cover _ s arcs hcov _ (hy j hj)
    have ex : translatedTraceSum (weightedVerticalTrace (rectangleClosureDisagreement L E F) w) (-L) h nx tx =
        translatedTraceSum (weightedVerticalTrace (rectangleDisagreement L E F) w) (-L) h nx tx := by
      unfold translatedTraceSum
      exact Finset.sum_congr rfl fun i hi ↦ weightedVerticalClosureDisagreement_eq L E F _ (hFX i hi) w
    have ey : translatedTraceSum (weightedHorizontalTrace (rectangleClosureDisagreement L E F) w) 0 h ny ty =
        translatedTraceSum (weightedHorizontalTrace (rectangleDisagreement L E F) w) 0 h ny ty := by
      unfold translatedTraceSum
      exact Finset.sum_congr rfl fun j hj ↦ weightedHorizontalClosureDisagreement_eq L E F _ (hFY j hj) w
    change translatedTraceSum _ (-L) h nx tx + translatedTraceSum _ 0 h ny ty ≤ _
    rw [ex,ey]
    exact hb

end TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

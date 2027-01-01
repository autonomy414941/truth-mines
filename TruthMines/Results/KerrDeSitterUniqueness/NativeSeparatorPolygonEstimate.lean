module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorGrid
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square estimate from actual finite straight interfaces

If the portion of a region's frontier in a square is covered by
finitely many true straight segments, a change of colour along a
horizontal or vertical segment must encounter that frontier. The
projections of the covering segments are measurable oscillation
majorants. Their integrated lengths are bounded by the actual
Euclidean lengths, giving the local majority error estimate (7.4).

The cover is a genuine geometric hypothesis. This module does not
assert that a global relaxed perimeter has such a cover, or that
clipping many square covers preserves its length without
multiplicity. The weighted segment length uses the exact linear
parametrization of the straight arc.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set Filter Classical
open scoped ENNReal Topology BigOperators
noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

variable {ι : Type*}

/-- Euclidean length of a straight segment in the actual coordinate
plane, rather than the max metric norm of a product type. -/
def euclideanSegmentLength (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1-q.1)^2+(p.2-q.2)^2)

/-- Weighted length of the actual straight segment, with its constant
speed Euclidean linear parametrization. -/
def weightedSegmentLength (w : ℝ × ℝ → ℝ) (p q : ℝ × ℝ) : ℝ :=
  euclideanSegmentLength p q * ∫ t in Icc (0:ℝ) 1, w ((1-t) • p + t • q)

private theorem frontier_on_segment {E : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (hp : p ∈ E) (hq : q ∉ E) :
    ∃ z ∈ segment ℝ p q, z ∈ frontier E := by
  by_contra h
  push Not at h
  have hcov : segment ℝ p q ⊆ interior E ∪ interior Eᶜ := by
    intro z hz
    rw [← compl_frontier_eq_union_interior]
    exact h z hz
  have hpi : p ∈ interior E := by
    rcases hcov (left_mem_segment ℝ p q) with h | h
    · exact h
    · exact (interior_subset h hp).elim
  have hdis : Disjoint (interior E) (interior Eᶜ) :=
    Disjoint.mono interior_subset interior_subset disjoint_compl_right
  have hsub := (convex_segment (𝕜 := ℝ) p q).isPreconnected.subset_left_of_subset_union
    isOpen_interior isOpen_interior hdis hcov ⟨p,left_mem_segment ℝ p q,hpi⟩
  exact hq (interior_subset (hsub (right_mem_segment ℝ p q)))

private theorem frontier_on_colour_change {E : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (hd : E.indicator (fun _ ↦ (1:ℝ)) p ≠ E.indicator (fun _ ↦ (1:ℝ)) q) :
    ∃ z ∈ segment ℝ p q, z ∈ frontier E := by
  classical
  by_cases hp : p ∈ E <;> by_cases hq : q ∈ E
  · exact (hd (by simp [hp,hq])).elim
  · exact frontier_on_segment hp hq
  · simpa only [segment_symm ℝ q p] using frontier_on_segment hq hp
  · exact (hd (by simp [hp,hq])).elim

private theorem indicator_colour (E : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    E.indicator (fun _ ↦ (1:ℝ)) p = 0 ∨ E.indicator (fun _ ↦ (1:ℝ)) p = 1 := by
  by_cases h : p ∈ E <;> simp [h]

private def projectionMajorant (s : Finset ι) (a b : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, (uIcc (a i) (b i)).indicator (fun _ ↦ (1:ℝ)) x

private theorem projectionMajorant_nonneg (s : Finset ι) (a b : ι → ℝ) (x : ℝ) :
    0 ≤ projectionMajorant s a b x := by
  classical
  apply Finset.sum_nonneg
  intro i _
  by_cases h : x ∈ uIcc (a i) (b i) <;> simp [h]

private theorem one_le_projectionMajorant (s : Finset ι) (a b : ι → ℝ) {i : ι} {x : ℝ}
    (hi : i ∈ s) (hx : x ∈ uIcc (a i) (b i)) :
    1 ≤ projectionMajorant s a b x := by
  classical
  have h := Finset.single_le_sum (f := fun j ↦ (uIcc (a j) (b j)).indicator (fun _ ↦ (1:ℝ)) x)
    (fun j _ ↦ by by_cases hj : x ∈ uIcc (a j) (b j) <;> simp [hj]) hi
  simpa [projectionMajorant, hx] using h

private theorem projectionMajorant_integrableOn (s : Finset ι) (a b : ι → ℝ) (c d : ℝ) :
    IntegrableOn (projectionMajorant s a b) (Icc c d) := by
  let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc c d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  unfold projectionMajorant IntegrableOn
  apply integrable_finsetSum
  intro i _
  exact (integrable_const (1:ℝ)).indicator measurableSet_uIcc

private theorem projectionMajorant_integral_le (s : Finset ι) (a b : ι → ℝ) (c d : ℝ) :
    (∫ x in Icc c d, projectionMajorant s a b x) ≤ ∑ i ∈ s, |a i-b i| := by
  let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc c d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  unfold projectionMajorant
  rw [integral_finsetSum s (fun i _ ↦ (integrable_const (1:ℝ)).indicator measurableSet_uIcc)]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_indicator measurableSet_uIcc, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply measurableSet_uIcc]
  have hle : (volume (uIcc (a i) (b i) ∩ Icc c d)).toReal ≤
      (volume (uIcc (a i) (b i))).toReal :=
    ENNReal.toReal_mono isCompact_uIcc.measure_lt_top.ne (measure_mono inter_subset_left)
  refine hle.trans ?_
  rw [uIcc, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max))]
  rcases le_total (a i) (b i) with hab | hba
  · rw [min_eq_left hab, max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith
  · rw [min_eq_right hba, max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba)]

private theorem abs_fst_le_length (p q : ℝ × ℝ) : |p.1-q.1| ≤ euclideanSegmentLength p q :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.2-q.2)])

private theorem abs_snd_le_length (p q : ℝ × ℝ) : |p.2-q.2| ≤ euclideanSegmentLength p q :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.1-q.1)])

/-- The elementary local relative-isoperimetric majority estimate,
when the actual frontier in the square has the supplied finite
straight-segment cover. The coefficient is a universal 2, multiplying
the mesh size and the sum of the true Euclidean lengths.

This uses no perimeter comparison hypothesis: the only geometric
hypothesis identifies genuine points of the interface with points on
the supplied segments. -/
theorem squareMajorityError_le_segmentCover (a b h : ℝ) (hh : 0 < h)
    (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) (s : Finset ι) (p q : ι → ℝ × ℝ)
    (hcover : frontier E ∩ (Icc a (a+h) ×ˢ Icc b (b+h)) ⊆
      ⋃ i ∈ s, segment ℝ (p i) (q i)) :
    squareMajorityError a b h (E.indicator (fun _ ↦ (1:ℝ))) ≤
      2*h * ∑ i ∈ s, euclideanSegmentLength (p i) (q i) := by
  classical
  let f : ℝ × ℝ → ℝ := E.indicator (fun _ ↦ 1)
  let A := projectionMajorant s (fun i ↦ (p i).2) (fun i ↦ (q i).2)
  let B := projectionMajorant s (fun i ↦ (p i).1) (fun i ↦ (q i).1)
  have hcolor (z : ℝ × ℝ) : f z = 0 ∨ f z = 1 := indicator_colour E z
  have habs (z z' : ℝ × ℝ) : |f z-f z'| ≤ 1 := by
    rcases hcolor z with hz | hz <;> rcases hcolor z' with hz' | hz' <;> simp [hz,hz']
  have hA : ∀ y ∈ Icc b (b+h), ∀ x ∈ Icc a (a+h), ∀ x' ∈ Icc a (a+h),
      |f (x,y) - f (x',y)| ≤ A y := by
    intro y hy x hx x' hx'
    by_cases heq : f (x,y) = f (x',y)
    · simpa [heq] using projectionMajorant_nonneg s (fun i ↦ (p i).2) (fun i ↦ (q i).2) y
    · obtain ⟨z,hz,hfront⟩ := frontier_on_colour_change heq
      have hzprod := Prod.segment_subset (𝕜 := ℝ) (x,y) (x',y) hz
      have hz2 : z.2 = y := by simpa using hzprod.2
      have hz1 : z.1 ∈ Icc a (a+h) :=
        (convex_Icc a (a+h)).segment_subset hx hx' hzprod.1
      obtain ⟨i,hi,hzi⟩ := Set.mem_iUnion₂.mp (hcover ⟨hfront,hz1,by simpa [hz2] using hy⟩)
      have hpj : y ∈ uIcc (p i).2 (q i).2 := by
        rw [← hz2]
        exact segment_subset_uIcc _ _ (Prod.segment_subset (𝕜 := ℝ) _ _ hzi).2
      exact (habs _ _).trans (one_le_projectionMajorant s _ _ hi hpj)
  have hB : ∀ x ∈ Icc a (a+h), ∀ y ∈ Icc b (b+h), ∀ y' ∈ Icc b (b+h),
      |f (x,y) - f (x,y')| ≤ B x := by
    intro x hx y hy y' hy'
    by_cases heq : f (x,y) = f (x,y')
    · simpa [heq] using projectionMajorant_nonneg s (fun i ↦ (p i).1) (fun i ↦ (q i).1) x
    · obtain ⟨z,hz,hfront⟩ := frontier_on_colour_change heq
      have hzprod := Prod.segment_subset (𝕜 := ℝ) (x,y) (x,y') hz
      have hz1 : z.1 = x := by simpa using hzprod.1
      have hz2 : z.2 ∈ Icc b (b+h) :=
        (convex_Icc b (b+h)).segment_subset hy hy' hzprod.2
      obtain ⟨i,hi,hzi⟩ := Set.mem_iUnion₂.mp (hcover ⟨hfront,by simpa [hz1] using hx,hz2⟩)
      have hpj : x ∈ uIcc (p i).1 (q i).1 := by
        rw [← hz1]
        exact segment_subset_uIcc _ _ (Prod.segment_subset (𝕜 := ℝ) _ _ hzi).1
      exact (habs _ _).trans (one_le_projectionMajorant s _ _ hi hpj)
  have hr := squareMajorityError_le_slices a b h hh f (measurable_const.indicator hE) hcolor A B
      (projectionMajorant_integrableOn s _ _ _ _) (projectionMajorant_integrableOn s _ _ _ _) hA hB
  refine hr.trans ?_
  have ha := projectionMajorant_integral_le s (fun i ↦ (p i).2) (fun i ↦ (q i).2) b (b+h)
  have hb := projectionMajorant_integral_le s (fun i ↦ (p i).1) (fun i ↦ (q i).1) a (a+h)
  have hsumA : (∫ y in Icc b (b+h), A y) ≤ ∑ i ∈ s, euclideanSegmentLength (p i) (q i) :=
    ha.trans (Finset.sum_le_sum fun i _ ↦ abs_snd_le_length _ _)
  have hsumB : (∫ x in Icc a (a+h), B x) ≤ ∑ i ∈ s, euclideanSegmentLength (p i) (q i) :=
    hb.trans (Finset.sum_le_sum fun i _ ↦ abs_fst_le_length _ _)
  calc
    _ ≤ h * ((∑ i ∈ s, euclideanSegmentLength (p i) (q i)) +
        ∑ i ∈ s, euclideanSegmentLength (p i) (q i)) :=
      mul_le_mul_of_nonneg_left (add_le_add hsumA hsumB) hh.le
    _ = _ := by ring

/-- A positive lower bound for the weight along an actual segment
bounds its Euclidean length by the weighted length. -/
theorem mul_length_le_weightedSegmentLength (w : ℝ × ℝ → ℝ) (p q : ℝ × ℝ) (m : ℝ)
    (hw : IntegrableOn (fun t : ℝ ↦ w ((1-t) • p + t • q)) (Icc (0:ℝ) 1))
    (hmin : ∀ z ∈ segment ℝ p q, m ≤ w z) :
    m * euclideanSegmentLength p q ≤ weightedSegmentLength w p q := by
  have hI : (∫ t in Icc (0:ℝ) 1, m) = m := by simp [measureReal_def, Real.volume_Icc]
  have hlower : m ≤ ∫ t in Icc (0:ℝ) 1, w ((1-t) • p + t • q) := by
    rw [← hI]
    apply integral_mono_ae (integrable_const _) hw
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
    exact hmin _ ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,rfl⟩
  unfold weightedSegmentLength
  rw [mul_comm m]
  exact mul_le_mul_of_nonneg_left hlower (Real.sqrt_nonneg _)

/-- Weighted local square error estimate on the genuine segment cover.
For instance, on a fixed interior strip the physical positive weight
has a lower bound m. No perimeter relaxation or global clipping
identity is assumed. -/
theorem squareMajorityError_le_weightedSegmentCover (a b h m : ℝ) (hh : 0 < h) (hm : 0 < m)
    (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) (s : Finset ι) (p q : ι → ℝ × ℝ)
    (hcover : frontier E ∩ (Icc a (a+h) ×ˢ Icc b (b+h)) ⊆
      ⋃ i ∈ s, segment ℝ (p i) (q i))
    (w : ℝ × ℝ → ℝ)
    (hw : ∀ i ∈ s, IntegrableOn (fun t : ℝ ↦ w ((1-t) • p i + t • q i)) (Icc (0:ℝ) 1))
    (hmin : ∀ i ∈ s, ∀ z ∈ segment ℝ (p i) (q i), m ≤ w z) :
    m * squareMajorityError a b h (E.indicator (fun _ ↦ (1:ℝ))) ≤
      2*h * ∑ i ∈ s, weightedSegmentLength w (p i) (q i) := by
  have hs := squareMajorityError_le_segmentCover a b h hh E hE s p q hcover
  have hl : (∑ i ∈ s, m * euclideanSegmentLength (p i) (q i)) ≤
      ∑ i ∈ s, weightedSegmentLength w (p i) (q i) :=
    Finset.sum_le_sum fun i hi ↦ mul_length_le_weightedSegmentLength w (p i) (q i) m (hw i hi) (hmin i hi)
  calc
    _ ≤ m*(2*h * ∑ i ∈ s, euclideanSegmentLength (p i) (q i)) :=
      mul_le_mul_of_nonneg_left hs hm.le
    _ = 2*h * (∑ i ∈ s, m * euclideanSegmentLength (p i) (q i)) := by
      rw [← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

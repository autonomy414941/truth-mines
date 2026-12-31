module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorPolygonEstimate
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual straight-segment clipping and multiplicity

For an actual straight segment and a closed convex cell, the affine
parameter preimage is a compact interval, possibly empty. Its clipped
Euclidean length is the original length times the Lebesgue measure of
that parameter interval. Overlapping cells are handled by an explicit
pointwise multiplicity bound, using the original weighted line
integral. This treats geometric clipping seams rather than counting
whole original segments separately in every cell.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set Filter Classical
open scoped ENNReal Topology BigOperators
noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

/-- The exact set of affine parameters for which the segment lies in
the closed convex clipping region. -/
def clipParameters (p q : ℝ × ℝ) (C : Set (ℝ × ℝ)) : Set ℝ :=
  Icc 0 1 ∩ (AffineMap.lineMap p q) ⁻¹' C

/-- Lower endpoint of the clip; the empty clip is encoded by the
zero-length parameter pair (0,0). -/
def clipLower (p q : ℝ × ℝ) (C : Set (ℝ × ℝ)) : ℝ :=
  if (clipParameters p q C).Nonempty then sInf (clipParameters p q C) else 0

/-- Upper endpoint of the clip. -/
def clipUpper (p q : ℝ × ℝ) (C : Set (ℝ × ℝ)) : ℝ :=
  if (clipParameters p q C).Nonempty then sSup (clipParameters p q C) else 0

/-- Actual Euclidean length of the clipped segment, with empty
intersection giving zero by the equal endpoint convention. -/
def clippedLength (p q : ℝ × ℝ) (C : Set (ℝ × ℝ)) : ℝ :=
  euclideanSegmentLength (AffineMap.lineMap p q (clipLower p q C))
    (AffineMap.lineMap p q (clipUpper p q C))

private theorem clipParameters_closed (p q : ℝ × ℝ) {C : Set (ℝ × ℝ)} (hC : IsClosed C) :
    IsClosed (clipParameters p q C) := by
  have hc : Continuous (AffineMap.lineMap p q : ℝ → ℝ × ℝ) := by
    change Continuous (fun t : ℝ ↦ AffineMap.lineMap p q t)
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  exact isClosed_Icc.inter (hC.preimage hc)

private theorem clipParameters_compact (p q : ℝ × ℝ) {C : Set (ℝ × ℝ)} (hC : IsClosed C) :
    IsCompact (clipParameters p q C) :=
  isCompact_Icc.of_isClosed_subset (clipParameters_closed p q hC) inter_subset_left

private theorem clipParameters_convex (p q : ℝ × ℝ) {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) :
    Convex ℝ (clipParameters p q C) :=
  (convex_Icc 0 1).inter (hC.affine_preimage (AffineMap.lineMap p q))

/-- Every nonempty clip of a straight segment to a closed convex cell
is literally an interval of the affine parameter. -/
theorem clipParameters_eq_Icc (p q : ℝ × ℝ) {C : Set (ℝ × ℝ)} (hC : IsClosed C)
    (hCv : Convex ℝ C) (hne : (clipParameters p q C).Nonempty) :
    clipParameters p q C = Icc (clipLower p q C) (clipUpper p q C) := by
  have hCompact := clipParameters_compact p q hC
  have hLeast := hCompact.isLeast_sInf hne
  have hGreatest := hCompact.isGreatest_sSup hne
  have hle := hLeast.2 hGreatest.1
  simp only [clipLower, clipUpper, ite_eq_left hne]
  apply Subset.antisymm
  · exact fun x hx ↦ ⟨hLeast.2 hx,hGreatest.2 hx⟩
  · rw [← segment_eq_Icc hle]
    exact (clipParameters_convex p q hCv).segment_subset hLeast.1 hGreatest.1

/-- Clipping retains every point of the original segment inside the
cell. For a nonempty clip the two endpoints are in the cell; for
an empty clip containment is vacuous. -/
theorem segment_inter_subset_clip (p q : ℝ × ℝ) {C : Set (ℝ × ℝ)} (hC : IsClosed C)
    (hCv : Convex ℝ C) :
    segment ℝ p q ∩ C ⊆
      segment ℝ (AffineMap.lineMap p q (clipLower p q C))
        (AffineMap.lineMap p q (clipUpper p q C)) := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := (segment_eq_image_lineMap ℝ p q ▸ hz.1)
  have hmem : t ∈ clipParameters p q C := ⟨ht,hz.2⟩
  have hne : (clipParameters p q C).Nonempty := ⟨t,hmem⟩
  rw [clipParameters_eq_Icc p q hC hCv hne] at hmem
  have hle := hmem.1.trans hmem.2
  rw [← image_segment (𝕜 := ℝ) (AffineMap.lineMap p q), segment_eq_Icc hle]
  exact mem_image_of_mem _ hmem

private theorem lineMap_length (p q : ℝ × ℝ) {l u : ℝ} (hlu : l ≤ u) :
    euclideanSegmentLength (AffineMap.lineMap p q l) (AffineMap.lineMap p q u) =
      (u-l) * euclideanSegmentLength p q := by
  unfold euclideanSegmentLength
  simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  have hf :
      ((1-l)*p.1+l*q.1-((1-u)*p.1+u*q.1))^2 +
        ((1-l)*p.2+l*q.2-((1-u)*p.2+u*q.2))^2 =
        (u-l)^2 * ((p.1-q.1)^2+(p.2-q.2)^2) := by ring
  rw [hf, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hlu)]

/-- The exact Euclidean clip length is speed times the measure of its
actual affine parameter preimage. In particular the empty case has
zero length, and there is no fictitious positive cost for a degenerate
clip. -/
theorem clippedLength_eq_measure (p q : ℝ × ℝ) {C : Set (ℝ × ℝ)} (hC : IsClosed C)
    (hCv : Convex ℝ C) :
    clippedLength p q C = euclideanSegmentLength p q * (volume : Measure ℝ).real
      (clipParameters p q C) := by
  by_cases hne : (clipParameters p q C).Nonempty
  · have heq := clipParameters_eq_Icc p q hC hCv hne
    have hn : (Icc (clipLower p q C) (clipUpper p q C)).Nonempty := heq ▸ hne
    have hle := nonempty_Icc.mp hn
    unfold clippedLength
    rw [lineMap_length p q hle, heq, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle), mul_comm]
  · have he : clipParameters p q C = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [clippedLength, clipLower, clipUpper, he, euclideanSegmentLength]

variable {κ : Type*}

/-- For a family of closed convex cells, a pointwise multiplicity
bound controls the sum of true clipped lengths weighted by a lower
bound m inside the cells. The RHS is the actual original weighted
straight-segment length, multiplied by the cell multiplicity K.

This avoids the spurious overcount of an entire original segment in
every cell. The actual measure of each clipped parameter interval is
used, including zero for a point intersection. -/
theorem weighted_clip_sum_le (s : Finset κ) (cells : κ → Set (ℝ × ℝ))
    (hClosed : ∀ j ∈ s, IsClosed (cells j)) (hConvex : ∀ j ∈ s, Convex ℝ (cells j))
    (K m : ℝ)
    (hCount : ∀ z, (∑ j ∈ s, (cells j).indicator (fun _ ↦ (1:ℝ)) z) ≤ K)
    (w : ℝ × ℝ → ℝ) (p q : ℝ × ℝ)
    (hw : IntegrableOn (fun t : ℝ ↦ w ((1-t) • p + t • q)) (Icc (0:ℝ) 1))
    (hnonneg : ∀ z ∈ segment ℝ p q, 0 ≤ w z)
    (hmin : ∀ j ∈ s, ∀ z ∈ segment ℝ p q, z ∈ cells j → m ≤ w z) :
    m * (∑ j ∈ s, clippedLength p q (cells j)) ≤ K * weightedSegmentLength w p q := by
  classical
  let I := Icc (0:ℝ) 1
  let μ := (volume : Measure ℝ).restrict I
  let _ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  let H : ℝ → ℝ := fun t ↦ w (AffineMap.lineMap p q t)
  let D (j : κ) := clipParameters p q (cells j)
  have hH : Integrable H μ := by simpa [H, μ, I, AffineMap.lineMap_apply_module, IntegrableOn] using hw
  have hDm (j : κ) (hj : j ∈ s) : MeasurableSet (D j) :=
    (clipParameters_closed p q (hClosed j hj)).measurableSet
  have hDsub (j : κ) : D j ⊆ I := inter_subset_left
  have hlen (j : κ) (hj : j ∈ s) :
      clippedLength p q (cells j) = euclideanSegmentLength p q * μ.real (D j) := by
    rw [clippedLength_eq_measure p q (hClosed j hj) (hConvex j hj)]
    congr 1
    simp only [μ, measureReal_def, Measure.restrict_apply (hDm j hj), inter_eq_left.mpr (hDsub j), D]
  have hLower (j : κ) (hj : j ∈ s) : m * μ.real (D j) ≤ ∫ t, (D j).indicator H t ∂μ := by
    have heq : (∫ t, (D j).indicator (fun _ ↦ m) t ∂μ) = m * μ.real (D j) := by
      rw [integral_indicator (hDm j hj), setIntegral_const, smul_eq_mul, mul_comm]
    rw [← heq]
    apply integral_mono_ae ((integrable_const _).indicator (hDm j hj)) (hH.indicator (hDm j hj))
    filter_upwards with t
    by_cases ht : t ∈ D j
    · simpa [ht,H] using hmin j hj _ (lineMap_mem_segment ℝ p q ht.1) ht.2
    · simp [ht]
  have hInt (j : κ) (hj : j ∈ s) : Integrable ((D j).indicator H) μ :=
    hH.indicator (hDm j hj)
  have hsum : (∑ j ∈ s, ∫ t, (D j).indicator H t ∂μ) ≤ K * ∫ t, H t ∂μ := by
    rw [← integral_finsetSum s hInt, ← integral_const_mul]
    apply integral_mono_ae (integrable_finsetSum s hInt) (hH.const_mul K)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := I) measurableSet_Icc] with t ht
    have hH0 : 0 ≤ H t := hnonneg _ (lineMap_mem_segment ℝ p q ht)
    have heq : (∑ j ∈ s, (D j).indicator H t) =
        (∑ j ∈ s, (cells j).indicator (fun _ ↦ (1:ℝ)) (AffineMap.lineMap p q t)) * H t := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hmem : AffineMap.lineMap p q t ∈ cells j
      · have hD : t ∈ D j := ⟨ht,hmem⟩
        simp [hD,hmem]
      · have hD : t ∉ D j := fun h ↦ hmem h.2
        simp [hD,hmem]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (hCount _) hH0
  have hlen0 : 0 ≤ euclideanSegmentLength p q := Real.sqrt_nonneg _
  have hwt : weightedSegmentLength w p q = euclideanSegmentLength p q * ∫ t, H t ∂μ := by
    simp only [weightedSegmentLength, H, μ, I, AffineMap.lineMap_apply_module]
  calc
    m * (∑ j ∈ s, clippedLength p q (cells j))
        = euclideanSegmentLength p q * ∑ j ∈ s, m * μ.real (D j) := by
      rw [Finset.sum_congr rfl hlen, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    _ ≤ euclideanSegmentLength p q * ∑ j ∈ s, ∫ t, (D j).indicator H t ∂μ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hLower) hlen0
    _ ≤ euclideanSegmentLength p q * (K * ∫ t, H t ∂μ) :=
      mul_le_mul_of_nonneg_left hsum hlen0
    _ = _ := by rw [hwt]; ring

variable {ι : Type*}

/-- The uniform grid minority-area estimate for a genuine finite
straight-segment frontier cover. Each edge is clipped to each actual
square; the sum of its clipped lengths is controlled by the explicit
pointwise grid multiplicity K and its original weighted line integral.

The grid may overlap along sides and corners, and the estimate
includes precisely the multiplicity allowance rather than assuming
disjointness of closed squares. The hypothesis identifying the
frontier with actual segments is explicit. -/
theorem squareGrid_majority_sum_le_weightedCover (s : Finset κ) (a b : κ → ℝ)
    (h K m : ℝ) (hh : 0 < h) (hm : 0 < m)
    (hCount : ∀ z, (∑ j ∈ s, (Icc (a j) (a j+h) ×ˢ Icc (b j) (b j+h)).indicator
        (fun _ ↦ (1:ℝ)) z) ≤ K)
    (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) (edges : Finset ι) (p q : ι → ℝ × ℝ)
    (hcover : frontier E ∩ (⋃ j ∈ s, Icc (a j) (a j+h) ×ˢ Icc (b j) (b j+h)) ⊆
      ⋃ i ∈ edges, segment ℝ (p i) (q i))
    (w : ℝ × ℝ → ℝ)
    (hw : ∀ i ∈ edges, IntegrableOn (fun t : ℝ ↦ w ((1-t) • p i + t • q i)) (Icc (0:ℝ) 1))
    (hnonneg : ∀ i ∈ edges, ∀ z ∈ segment ℝ (p i) (q i), 0 ≤ w z)
    (hmin : ∀ i ∈ edges, ∀ j ∈ s, ∀ z ∈ segment ℝ (p i) (q i),
      z ∈ Icc (a j) (a j+h) ×ˢ Icc (b j) (b j+h) → m ≤ w z) :
    m * ∑ j ∈ s, squareMajorityError (a j) (b j) h (E.indicator (fun _ ↦ (1 : ℝ))) ≤
      2*h*K * ∑ i ∈ edges, weightedSegmentLength w (p i) (q i) := by
  classical
  let cells (j : κ) := Icc (a j) (a j+h) ×ˢ Icc (b j) (b j+h)
  have hClosed (j : κ) (_ : j ∈ s) : IsClosed (cells j) :=
    isClosed_Icc.prod isClosed_Icc
  have hConvex (j : κ) (_ : j ∈ s) : Convex ℝ (cells j) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  have hlocal (j : κ) (hj : j ∈ s) :
      squareMajorityError (a j) (b j) h (E.indicator (fun _ ↦ (1:ℝ))) ≤
        2*h * ∑ i ∈ edges, clippedLength (p i) (q i) (cells j) := by
    let pc (i : ι) := AffineMap.lineMap (p i) (q i) (clipLower (p i) (q i) (cells j))
    let qc (i : ι) := AffineMap.lineMap (p i) (q i) (clipUpper (p i) (q i) (cells j))
    have hlocalCover : frontier E ∩ cells j ⊆ ⋃ i ∈ edges, segment ℝ (pc i) (qc i) := by
      intro z hz
      obtain ⟨i,hi,hzi⟩ := Set.mem_iUnion₂.mp
        (hcover ⟨hz.1,Set.mem_iUnion₂.mpr ⟨j,hj,hz.2⟩⟩)
      exact Set.mem_iUnion₂.mpr ⟨i,hi,segment_inter_subset_clip (p i) (q i)
        (hClosed j hj) (hConvex j hj) ⟨hzi,hz.2⟩⟩
    exact squareMajorityError_le_segmentCover (a j) (b j) h hh E hE edges pc qc hlocalCover
  have hedge (i : ι) (hi : i ∈ edges) :
      m * ∑ j ∈ s, clippedLength (p i) (q i) (cells j) ≤
        K * weightedSegmentLength w (p i) (q i) :=
    weighted_clip_sum_le s cells hClosed hConvex K m hCount w (p i) (q i)
      (hw i hi) (hnonneg i hi) (hmin i hi)
  calc
    _ ≤ m * ∑ j ∈ s, (2*h * ∑ i ∈ edges, clippedLength (p i) (q i) (cells j)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlocal) hm.le
    _ = 2*h * ∑ i ∈ edges, m * ∑ j ∈ s, clippedLength (p i) (q i) (cells j) := by
      simp_rw [← Finset.mul_sum, Finset.sum_comm (s := s) (t := edges)]
      ring
    _ ≤ 2*h * ∑ i ∈ edges, K * weightedSegmentLength w (p i) (q i) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hedge) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

end TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

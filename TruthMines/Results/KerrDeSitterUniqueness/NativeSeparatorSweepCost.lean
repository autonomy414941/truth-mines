module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorCellSweep
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Constructions.SumProd
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.Nodup

/-!
# The geometric allowance and decrease-first ordering for a cell sweep

The new geometric frontier from a straight sweep lies on the four
actual cell sides and the moving straight segment. Their original
weighted line integrals are bounded by five times the mesh size
times a bound on the weight. Finite cell costs are ordered by doing
decreases first. These estimates do not assert that a given region's
regular perimeter has already been identified with the cell costs.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set Filter Classical
open scoped BigOperators ENNReal
noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

private theorem horizontal_mem_segment (a b y x : ℝ) (hx : x ∈ Icc a b) :
    (x,y) ∈ segment ℝ (a,y) (b,y) := by
  have hx' : x ∈ segment ℝ a b := segment_eq_Icc (hx.1.trans hx.2) ▸ hx
  obtain ⟨u,v,hu,hv,hs,hxv⟩ := hx'
  refine ⟨u,v,hu,hv,hs,Prod.ext ?_ ?_⟩
  · exact hxv
  · change u*y+v*y = y
    nlinarith [congrArg (fun t : ℝ ↦ t*y) hs]

private theorem vertical_mem_segment (c d x y : ℝ) (hy : y ∈ Icc c d) :
    (x,y) ∈ segment ℝ (x,c) (x,d) := by
  have hy' : y ∈ segment ℝ c d := segment_eq_Icc (hy.1.trans hy.2) ▸ hy
  obtain ⟨u,v,hu,hv,hs,hyv⟩ := hy'
  refine ⟨u,v,hu,hv,hs,Prod.ext ?_ ?_⟩
  · change u*x+v*x = x
    nlinarith [congrArg (fun t : ℝ ↦ t*x) hs]
  · exact hyv

/-- The four literal coordinate side segments of the cell. -/
def cellSides (a b c d : ℝ) : Set (ℝ × ℝ) :=
  (segment ℝ (a,c) (b,c) ∪ segment ℝ (a,d) (b,d)) ∪
    (segment ℝ (a,c) (a,d) ∪ segment ℝ (b,c) (b,d))

theorem rectangle_frontier_subset_cellSides (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    frontier (Icc a b ×ˢ Icc c d) ⊆ cellSides a b c d := by
  rw [frontier_prod_eq,isClosed_Icc.closure_eq,isClosed_Icc.closure_eq,frontier_Icc hab,frontier_Icc hcd]
  intro z hz
  rcases hz with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have h : z.2 = c ∨ z.2 = d := by simpa using hy
    rcases h with he | he
    · exact Or.inl (Or.inl (by simpa only [← he,Prod.mk.eta] using horizontal_mem_segment a b z.2 z.1 hx))
    · exact Or.inl (Or.inr (by simpa only [← he,Prod.mk.eta] using horizontal_mem_segment a b z.2 z.1 hx))
  · have h : z.1 = a ∨ z.1 = b := by simpa using hx
    rcases h with he | he
    · exact Or.inr (Or.inl (by simpa only [← he,Prod.mk.eta] using vertical_mem_segment c d z.1 z.2 hy))
    · exact Or.inr (Or.inr (by simpa only [← he,Prod.mk.eta] using vertical_mem_segment c d z.1 z.2 hy))

/-- The cut introduces no new possible frontier besides the literal
four sides and the moving vertical segment. -/
theorem sweepCut_frontier_subset_segments (a b c d t : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    frontier (sweepCut (Icc a b ×ˢ Icc c d) t) ⊆
      cellSides a b c d ∪ segment ℝ (t,c) (t,d) := by
  let C : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  have hC : IsClosed C := isClosed_Icc.prod isClosed_Icc
  have hhalf : Prod.fst ⁻¹' Iio t = Iio t ×ˢ (univ : Set ℝ) := by ext z; simp
  intro z hz
  change z ∈ frontier (C ∩ Prod.fst ⁻¹' Iio t) at hz
  rcases frontier_inter_subset C (Prod.fst ⁻¹' Iio t) hz with h | h
  · exact Or.inl (rectangle_frontier_subset_cellSides a b c d hab hcd h.1)
  · have hzC : z ∈ C := by simpa [hC.closure_eq] using h.1
    have hzF := h.2
    rw [hhalf,frontier_prod_univ_eq] at hzF
    have hx : z.1 = t := by
      have hmem := hzF.1
      rw [frontier,closure_Iio,interior_Iio] at hmem
      exact le_antisymm hmem.1 (le_of_not_gt hmem.2)
    exact Or.inr (by simpa only [← hx,Prod.mk.eta] using vertical_mem_segment c d z.1 z.2 hzC.2)

/-- For a continuous weight bounded above on a true straight
segment, its weighted length is bounded by that constant times
its Euclidean length. -/
theorem weightedSegmentLength_le (w : ℝ × ℝ → ℝ) (hw : Continuous w) (p q : ℝ × ℝ)
    (M : ℝ) (hM : ∀ z ∈ segment ℝ p q, w z ≤ M) :
    weightedSegmentLength w p q ≤ M*euclideanSegmentLength p q := by
  have hcont : Continuous (fun t : ℝ ↦ w ((1-t) • p+t • q)) := by fun_prop
  have hI : IntegrableOn (fun t : ℝ ↦ w ((1-t) • p+t • q)) (Icc (0:ℝ) 1) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hConst : IntegrableOn (fun _ : ℝ ↦ M) (Icc (0:ℝ) 1) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hle : (∫ t in Icc (0:ℝ) 1, w ((1-t) • p+t • q)) ≤ M := by
    calc
      _ ≤ ∫ t in Icc (0:ℝ) 1, M := by
        apply integral_mono_ae hI hConst
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
        exact hM _ ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,rfl⟩
      _ = _ := by simp [measureReal_def,Real.volume_Icc]
  unfold weightedSegmentLength
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)

private theorem horizontal_segment_length (a b y : ℝ) (hab : a ≤ b) :
    euclideanSegmentLength (a,y) (b,y) = b-a := by
  simp [euclideanSegmentLength,Real.sqrt_sq_eq_abs,abs_of_nonpos (sub_nonpos.mpr hab)]

private theorem vertical_segment_length (c d x : ℝ) (hcd : c ≤ d) :
    euclideanSegmentLength (x,c) (x,d) = d-c := by
  simp [euclideanSegmentLength,Real.sqrt_sq_eq_abs,abs_of_nonpos (sub_nonpos.mpr hcd)]

/-- The exact sum of original weighted line integrals on the four
cell side segments and the moving vertical segment. -/
def sweepBoundaryLength (w : ℝ × ℝ → ℝ) (a b c d t : ℝ) : ℝ :=
  weightedSegmentLength w (a,c) (b,c) + weightedSegmentLength w (a,d) (b,d) +
  weightedSegmentLength w (a,c) (a,d) + weightedSegmentLength w (b,c) (b,d) +
  weightedSegmentLength w (t,c) (t,d)

/-- The maximum allowance for the four sides and one moving
straight segment of a rectangular cell of side lengths at most h. -/
theorem sweepBoundaryLength_le (w : ℝ × ℝ → ℝ) (hw : Continuous w) (a b c d t h M : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (ht : t ∈ Icc a b)
    (hx : b-a ≤ h) (hy : d-c ≤ h) (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ Icc a b ×ˢ Icc c d, w z ≤ M) :
    sweepBoundaryLength w a b c d t ≤ 5*M*h := by
  let C : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  have hCv : Convex ℝ C := (convex_Icc _ _).prod (convex_Icc _ _)
  have hbound (p q : ℝ × ℝ) (hp : p ∈ C) (hq : q ∈ C) :
      weightedSegmentLength w p q ≤ M*euclideanSegmentLength p q :=
    weightedSegmentLength_le w hw p q M (fun z hz ↦ hM z (hCv.segment_subset hp hq hz))
  have h1 := hbound (a,c) (b,c) ⟨⟨le_rfl,hab⟩,⟨le_rfl,hcd⟩⟩ ⟨⟨hab,le_rfl⟩,⟨le_rfl,hcd⟩⟩
  have h2 := hbound (a,d) (b,d) ⟨⟨le_rfl,hab⟩,⟨hcd,le_rfl⟩⟩ ⟨⟨hab,le_rfl⟩,⟨hcd,le_rfl⟩⟩
  have h3 := hbound (a,c) (a,d) ⟨⟨le_rfl,hab⟩,⟨le_rfl,hcd⟩⟩ ⟨⟨le_rfl,hab⟩,⟨hcd,le_rfl⟩⟩
  have h4 := hbound (b,c) (b,d) ⟨⟨hab,le_rfl⟩,⟨le_rfl,hcd⟩⟩ ⟨⟨hab,le_rfl⟩,⟨hcd,le_rfl⟩⟩
  have h5 := hbound (t,c) (t,d) ⟨ht,⟨le_rfl,hcd⟩⟩ ⟨ht,⟨hcd,le_rfl⟩⟩
  rw [horizontal_segment_length a b c hab] at h1
  rw [horizontal_segment_length a b d hab] at h2
  rw [vertical_segment_length c d a hcd] at h3
  rw [vertical_segment_length c d b hcd] at h4
  rw [vertical_segment_length c d t hcd] at h5
  unfold sweepBoundaryLength
  linarith [mul_le_mul_of_nonneg_left hx hM0,mul_le_mul_of_nonneg_left hy hM0]

variable {ι : Type*} [DecidableEq ι]

/-- Interior cost at a completed cell replacement stage. -/
def mixedInteriorCost (s F : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, if i ∈ F then q i else p i

/-- The cells whose interior cost does not increase. -/
def nonincreasingCells (s : Finset ι) (p q : ι → ℝ) : Finset ι :=
  s.filter fun i ↦ q i ≤ p i

/-- At any completed stage in a decrease-first ordering the interior
cost is at most the larger total endpoint cost. The proof uses the
actual cell costs, with no assumptions about their distribution. -/
theorem mixedInteriorCost_le_max (s F : Finset ι) (p q : ι → ℝ)
    (hOrder : F ⊆ nonincreasingCells s p q ∨ nonincreasingCells s p q ⊆ F) :
    mixedInteriorCost s F p q ≤ max (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  unfold mixedInteriorCost
  rcases hOrder with h | h
  · apply le_trans _ (le_max_left _ _)
    apply Finset.sum_le_sum
    intro i hi
    by_cases hF : i ∈ F
    · simpa [hF] using (Finset.mem_filter.mp (h hF)).2
    · simp [hF]
  · apply le_trans _ (le_max_right _ _)
    apply Finset.sum_le_sum
    intro i hi
    by_cases hF : i ∈ F
    · simp [hF]
    · have hpq : p i ≤ q i := le_of_lt (lt_of_not_ge (fun hle ↦ hF (h (Finset.mem_filter.mpr ⟨hi,hle⟩))))
      simpa [hF] using hpq

/-- Replace the nonincreasing cells first, followed by all other
cells in arbitrary finite orders. -/
def decreaseFirstOrder (s : Finset ι) (p q : ι → ℝ) : List ι :=
  (nonincreasingCells s p q).toList ++ (s \ nonincreasingCells s p q).toList

theorem decreaseFirstOrder_toFinset (s : Finset ι) (p q : ι → ℝ) :
    (decreaseFirstOrder s p q).toFinset = s := by
  ext i
  simp [decreaseFirstOrder,nonincreasingCells]
  tauto

theorem decreaseFirstOrder_prefix (s : Finset ι) (p q : ι → ℝ) (n : ℕ) :
    ((decreaseFirstOrder s p q).take n).toFinset ⊆ nonincreasingCells s p q ∨
      nonincreasingCells s p q ⊆ ((decreaseFirstOrder s p q).take n).toFinset := by
  let D := nonincreasingCells s p q
  change ((D.toList ++ (s \ D).toList).take n).toFinset ⊆ D ∨
    D ⊆ ((D.toList ++ (s \ D).toList).take n).toFinset
  by_cases hn : n ≤ D.toList.length
  · left
    rw [List.take_append_of_le_length hn]
    intro i hi
    exact Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hi))
  · right
    rw [List.take_append]
    intro i hi
    apply List.mem_toFinset.mpr
    apply List.mem_append.mpr
    left
    rw [List.take_of_length_le (le_of_not_ge hn)]
    exact Finset.mem_toList.mpr hi

/-- Hence every actual prefix of the finite decrease-first ordering
has the required interior cost bound. -/
theorem decreaseFirstOrder_prefix_cost_le (s : Finset ι) (p q : ι → ℝ) (n : ℕ) :
    mixedInteriorCost s ((decreaseFirstOrder s p q).take n).toFinset p q
      ≤ max (∑ i ∈ s, p i) (∑ i ∈ s, q i) :=
  mixedInteriorCost_le_max s _ p q (decreaseFirstOrder_prefix s p q n)

/-- During the erase half of a sweep, only the unswept portion of
the old interface persists, besides the actual five possible newly
introduced segments. -/
theorem frontier_erase_sweep_subset (E : Set (ℝ × ℝ)) (a b c d t : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) :
    frontier (patchRegion E ∅ (sweepCut (Icc a b ×ˢ Icc c d) t)) ⊆
      (frontier E ∩ closure (sweepCut (Icc a b ×ˢ Icc c d) t)ᶜ) ∪
        (cellSides a b c d ∪ segment ℝ (t,c) (t,d)) := by
  intro z hz
  have hz' := frontier_patchRegion_subset E ∅ (sweepCut (Icc a b ×ˢ Icc c d) t) hz
  rcases hz' with (h | h) | h
  · exact Or.inl h
  · simp at h
  · exact Or.inr (sweepCut_frontier_subset_segments a b c d t hab hcd h)

/-- During the insert half, the old interface outside the cell
persists and only the swept portion of the new interface may occur
inside. Other frontier points are covered by the four actual sides
and moving segment. This is a literal geometric inclusion; the
identification of the regular perimeter with the remaining arcs is
a separate step. -/
theorem frontier_insert_sweep_subset (E F : Set (ℝ × ℝ)) (a b c d t : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) :
    frontier (patchRegion (patchRegion E ∅ (Icc a b ×ˢ Icc c d)) F
      (sweepCut (Icc a b ×ˢ Icc c d) t)) ⊆
      ((frontier E ∩ closure (Icc a b ×ˢ Icc c d)ᶜ) ∪
        (frontier F ∩ closure (sweepCut (Icc a b ×ˢ Icc c d) t))) ∪
        (cellSides a b c d ∪ segment ℝ (t,c) (t,d)) := by
  intro z hz
  have hz' := frontier_patchRegion_subset (patchRegion E ∅ (Icc a b ×ˢ Icc c d)) F
    (sweepCut (Icc a b ×ˢ Icc c d) t) hz
  rcases hz' with (h | h) | h
  · rcases frontier_patchRegion_subset E ∅ (Icc a b ×ˢ Icc c d) h.1 with (h' | h') | h'
    · exact Or.inl (Or.inl h')
    · simp at h'
    · exact Or.inr (Or.inl (rectangle_frontier_subset_cellSides a b c d hab hcd h'))
  · exact Or.inl (Or.inr h)
  · exact Or.inr (sweepCut_frontier_subset_segments a b c d t hab hcd h)

theorem decreaseFirstOrder_nodup (s : Finset ι) (p q : ι → ℝ) :
    (decreaseFirstOrder s p q).Nodup := by
  let D := nonincreasingCells s p q
  change (D.toList ++ (s \ D).toList).Nodup
  rw [List.nodup_append']
  refine ⟨D.nodup_toList,(s \ D).nodup_toList,?_⟩
  intro i hi hj
  exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hj)).2 (Finset.mem_toList.mp hi)

/-- If the current cell interior cost is bounded by the greater of
its old and new costs (as in erase and insert), it is enough that
both adjacent completed stages are in the decrease-first order.
Then the intermediate interior cost is also bounded by the larger
endpoint total. The geometric seam allowance is independent. -/
theorem partialInteriorCost_le_max (s F : Finset ι) (p q : ι → ℝ) (j : ι)
    (hjF : j ∉ F) (r : ℝ) (hr : r ≤ max (p j) (q j))
    (hOrder : F ⊆ nonincreasingCells s p q ∨ nonincreasingCells s p q ⊆ F)
    (hOrder' : insert j F ⊆ nonincreasingCells s p q ∨ nonincreasingCells s p q ⊆ insert j F) :
    (∑ i ∈ s, if i = j then r else if i ∈ F then q i else p i) ≤
      max (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  rcases le_max_iff.mp hr with hp | hq
  · apply le_trans _ (mixedInteriorCost_le_max s F p q hOrder)
    unfold mixedInteriorCost
    apply Finset.sum_le_sum
    intro i hi
    by_cases he : i = j
    · subst i; simpa [hjF] using hp
    · simp [he]
  · apply le_trans _ (mixedInteriorCost_le_max s (insert j F) p q hOrder')
    unfold mixedInteriorCost
    apply Finset.sum_le_sum
    intro i hi
    by_cases he : i = j
    · subst i; simpa using hq
    · simp [he]

end TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

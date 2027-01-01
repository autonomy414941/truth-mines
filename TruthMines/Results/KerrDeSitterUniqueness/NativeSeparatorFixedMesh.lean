module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorSegmentClipping
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max

/-!
# Actual fixed square meshes in the separator rectangle

The cells are closed squares of side h, starting at the lower left of
the interior strip. Their multiplicity is at most four, including on
the grid boundaries. The uncovered area consists of the two polar
strips and the two residual boundary strips. Together with clipping
the true interface segments, this proves compactness from a genuine
weighted frontier-length bound on the regular representatives.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set Classical
open scoped ENNReal BigOperators
noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

/-- One actual closed mesh interval. -/
def meshInterval (a h : ℝ) (i : ℕ) : Set ℝ :=
  Icc (a+(i:ℝ)*h) (a+(i:ℝ)*h+h)

theorem meshInterval_subset (a h : ℝ) (hh : 0 ≤ h) {i n : ℕ} (hi : i < n) :
    meshInterval a h i ⊆ Icc a (a+(n:ℝ)*h) := by
  intro x hx
  change a+(i:ℝ)*h ≤ x ∧ x ≤ a+(i:ℝ)*h+h at hx
  have hin : (i:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hi
  have hh' := mul_le_mul_of_nonneg_right hin hh
  have hi0 : 0 ≤ (i:ℝ)*h := by positivity
  exact ⟨by linarith [hx.1],by nlinarith [hx.2]⟩

/-- Positive-length mesh intervals cover precisely the rectangle up to
the final complete interval. -/
theorem union_meshIntervals (a h : ℝ) (hh : 0 ≤ h) (n : ℕ) (hn : 0 < n) :
    (⋃ i ∈ Finset.range n, meshInterval a h i) = Icc a (a+(n:ℝ)*h) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp hx
    exact meshInterval_subset a h hh (Finset.mem_range.mp hi) hxi
  · induction n with
    | zero => omega
    | succ n ih =>
      intro hx
      have hx' : a ≤ x ∧ x ≤ a+((n:ℝ)+1)*h := by
        simpa only [Set.mem_Icc, Nat.cast_succ] using hx
      by_cases h0 : n = 0
      · subst n
        exact Set.mem_iUnion₂.mpr ⟨0,by simp,by simpa [meshInterval] using hx'⟩
      · by_cases hcut : x ≤ a+(n:ℝ)*h
        · obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp (ih (Nat.pos_of_ne_zero h0) ⟨hx'.1,hcut⟩)
          exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr
            (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)),hxi⟩
        · exact Set.mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n),
            ⟨le_of_lt (lt_of_not_ge hcut),by nlinarith [hx'.2]⟩⟩

/-- At any real point at most two closed positive-length mesh
intervals can meet. The bound holds even at exact grid endpoints. -/
theorem meshInterval_multiplicity (a h : ℝ) (hh : 0 < h) (n : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range n, (meshInterval a h i).indicator (fun _ ↦ (1:ℝ)) x) ≤ 2 := by
  classical
  let F := (Finset.range n).filter fun i ↦ x ∈ meshInterval a h i
  have hc : F.card ≤ 2 := by
    by_cases he : F.Nonempty
    · let k := F.min' he
      have hk : k ∈ F := Finset.min'_mem _ _
      have hs : F ⊆ ({k,k+1} : Finset ℕ) := by
        intro i hi
        have hki : k ≤ i := Finset.min'_le _ _ hi
        have hxk := (Finset.mem_filter.mp hk).2
        have hxi := (Finset.mem_filter.mp hi).2
        change a+(k:ℝ)*h ≤ x ∧ x ≤ a+(k:ℝ)*h+h at hxk
        change a+(i:ℝ)*h ≤ x ∧ x ≤ a+(i:ℝ)*h+h at hxi
        have hmul : (i:ℝ)*h ≤ ((k:ℝ)+1)*h := by nlinarith [hxk.2,hxi.1]
        have hle : (i:ℝ) ≤ (k:ℝ)+1 := le_of_mul_le_mul_right hmul hh
        have hNat : i ≤ k+1 := by exact_mod_cast hle
        have hij : i = k ∨ i = k+1 := by omega
        rcases hij with hij | hij <;> simp [hij]
      exact (Finset.card_le_card hs).trans (by simp)
    · have he' : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      simp [he']
  have heq : (∑ i ∈ Finset.range n, (meshInterval a h i).indicator (fun _ ↦ (1:ℝ)) x)
      = (F.card:ℝ) := by
    unfold F
    simp [Set.indicator_apply]
  rw [heq]
  exact_mod_cast hc

/-- The finite pairs of complete mesh intervals. -/
def meshIndices (nx ny : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range nx).product (Finset.range ny)

/-- The actual square cell in the rectangle, with bottom offset δ. -/
def meshSquare (L δ h : ℝ) (i : ℕ × ℕ) : Set (ℝ × ℝ) :=
  meshInterval (-L) h i.1 ×ˢ meshInterval δ h i.2

theorem measurableSet_meshSquare (L δ h : ℝ) (i : ℕ × ℕ) :
    MeasurableSet (meshSquare L δ h i) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem meshSquare_subset (L δ h : ℝ) (hh : 0 ≤ h) (nx ny : ℕ)
    (hx : (nx:ℝ)*h ≤ 2*L) (hy : (ny:ℝ)*h ≤ Real.pi-2*δ)
    {i : ℕ × ℕ} (hi : i ∈ meshIndices nx ny) :
    meshSquare L δ h i ⊆ Icc (-L) L ×ˢ Icc δ (Real.pi-δ) := by
  have hi' := Finset.mem_product.mp hi
  intro z hz
  have h1 := meshInterval_subset (-L) h hh (Finset.mem_range.mp hi'.1) hz.1
  have h2 := meshInterval_subset δ h hh (Finset.mem_range.mp hi'.2) hz.2
  exact ⟨⟨h1.1,by linarith [h1.2]⟩,⟨h2.1,by linarith [h2.2]⟩⟩

theorem meshSquare_union (L δ h : ℝ) (hh : 0 ≤ h) (nx ny : ℕ)
    (hnx : 0 < nx) (hny : 0 < ny) :
    gridUnion (meshIndices nx ny) (meshSquare L δ h) =
      Icc (-L) (-L+(nx:ℝ)*h) ×ˢ Icc δ (δ+(ny:ℝ)*h) := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,hzi⟩ := Set.mem_iUnion₂.mp hz
    have hi' := Finset.mem_product.mp hi
    exact ⟨meshInterval_subset (-L) h hh (Finset.mem_range.mp hi'.1) hzi.1,
      meshInterval_subset δ h hh (Finset.mem_range.mp hi'.2) hzi.2⟩
  · intro hz
    have hx : z.1 ∈ ⋃ i ∈ Finset.range nx, meshInterval (-L) h i := by
      rw [union_meshIntervals (-L) h hh nx hnx]
      exact hz.1
    have hy : z.2 ∈ ⋃ i ∈ Finset.range ny, meshInterval δ h i := by
      rw [union_meshIntervals δ h hh ny hny]
      exact hz.2
    obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨j,hj,hyj⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_iUnion₂.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,⟨hxi,hyj⟩⟩

/-- Four is a pointwise bound for the number of closed mesh squares
meeting any point, not an almost-everywhere disjointness assumption. -/
theorem meshSquare_multiplicity (L δ h : ℝ) (hh : 0 < h) (nx ny : ℕ) (z : ℝ × ℝ) :
    (∑ i ∈ meshIndices nx ny, (meshSquare L δ h i).indicator (fun _ ↦ (1:ℝ)) z) ≤ 4 := by
  let f (i : ℕ) := (meshInterval (-L) h i).indicator (fun _ ↦ (1:ℝ)) z.1
  let g (j : ℕ) := (meshInterval δ h j).indicator (fun _ ↦ (1:ℝ)) z.2
  have he (i j : ℕ) : (meshSquare L δ h (i,j)).indicator (fun _ ↦ (1:ℝ)) z = f i * g j := by
    by_cases hi : z.1 ∈ meshInterval (-L) h i <;>
      by_cases hj : z.2 ∈ meshInterval δ h j <;>
      simp [meshSquare, f, g, Set.indicator_apply, hi, hj]
  have hg0 (j : ℕ) : 0 ≤ g j := by by_cases hj : z.2 ∈ meshInterval δ h j <;> simp [g,Set.indicator_apply,hj]
  have heq : (∑ i ∈ meshIndices nx ny, (meshSquare L δ h i).indicator (fun _ ↦ (1:ℝ)) z)
      = (∑ i ∈ Finset.range nx, f i) * (∑ j ∈ Finset.range ny, g j) := by
    change (∑ i ∈ ((Finset.range nx) ×ˢ (Finset.range ny)), (meshSquare L δ h i).indicator (fun _ ↦ (1:ℝ)) z) = _
    rw [Finset.sum_product]
    simp_rw [he, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [heq]
  calc
    _ ≤ 2 * 2 := mul_le_mul (meshInterval_multiplicity (-L) h hh nx z.1)
      (meshInterval_multiplicity δ h hh ny z.2)
      (Finset.sum_nonneg fun i _ ↦ hg0 i) (by norm_num)
    _ = 4 := by norm_num

/-- The number of complete intervals in a side of length w. -/
def meshCount (w h : ℝ) : ℕ := ⌊w/h⌋₊

theorem meshCount_bounds (w h : ℝ) (hh : 0 < h) (hw : h < w) :
    0 < meshCount w h ∧ (meshCount w h:ℝ)*h ≤ w ∧ w < ((meshCount w h:ℝ)+1)*h := by
  have hnon : 0 ≤ w/h := div_nonneg (by linarith) hh.le
  have h1 : (meshCount w h:ℝ) ≤ w/h := Nat.floor_le hnon
  have h2 : w/h < (meshCount w h:ℝ)+1 := Nat.lt_floor_add_one _
  have h1' := (le_div_iff₀ hh).mp h1
  have h2' := (div_lt_iff₀ hh).mp h2
  refine ⟨?_,h1',h2'⟩
  by_contra hn
  have hz : meshCount w h = 0 := by omega
  rw [hz] at h2'
  norm_num at h2'
  linarith

/-- Exact area of the uncovered part of the native separator rectangle.
This includes both omitted polar strips and the residual side strips. -/
theorem meshSquare_omitted_area (L δ h : ℝ) (hL : 0 < L) (hδ : 0 ≤ δ)
    (hh : 0 < h) (hx : h < 2*L) (hy : h < Real.pi-2*δ) :
    (rectangleMeasure L).real
      (gridUnion (meshIndices (meshCount (2*L) h) (meshCount (Real.pi-2*δ) h))
        (meshSquare L δ h))ᶜ
      ≤ 4*L*δ + h*(Real.pi+2*L) := by
  let nx := meshCount (2*L) h
  let ny := meshCount (Real.pi-2*δ) h
  obtain ⟨hnx,hx1,hx2⟩ := meshCount_bounds (2*L) h hh hx
  obtain ⟨hny,hy1,hy2⟩ := meshCount_bounds (Real.pi-2*δ) h hh hy
  change 0 < nx at hnx
  change 0 < ny at hny
  change (nx:ℝ)*h ≤ 2*L at hx1
  change 2*L < ((nx:ℝ)+1)*h at hx2
  change (ny:ℝ)*h ≤ Real.pi-2*δ at hy1
  change Real.pi-2*δ < ((ny:ℝ)+1)*h at hy2
  let K : Set (ℝ × ℝ) := Icc (-L) (-L+(nx:ℝ)*h) ×ˢ Icc δ (δ+(ny:ℝ)*h)
  have hKm : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hn0 : 0 ≤ (nx:ℝ)*h := by positivity
  have hm0 : 0 ≤ (ny:ℝ)*h := by positivity
  have hKR : K ⊆ Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi := by
    intro z hz
    exact ⟨⟨hz.1.1,by linarith [hz.1.2]⟩,⟨hδ.trans hz.2.1,by linarith [hz.2.2]⟩⟩
  have htotal : (rectangleMeasure L).real univ = 2*L*Real.pi := by
    rw [measureReal_def, rectangleMeasure, Measure.restrict_apply_univ]
    change (((volume : Measure ℝ).prod volume) (Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi)).toReal = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ L - -L),
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - 0)]
    ring
  have harea : (rectangleMeasure L).real K = ((nx:ℝ)*h)*((ny:ℝ)*h) := by
    rw [measureReal_def, rectangleMeasure, Measure.restrict_apply hKm, inter_eq_left.mpr hKR]
    change (((volume : Measure ℝ).prod volume)
      (Icc (-L) (-L+(nx:ℝ)*h) ×ˢ Icc δ (δ+(ny:ℝ)*h))).toReal = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ -L+(nx:ℝ)*h - -L),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ δ+(ny:ℝ)*h-δ)]
    ring
  change (rectangleMeasure L).real (gridUnion (meshIndices nx ny) (meshSquare L δ h))ᶜ ≤ _
  rw [meshSquare_union L δ h hh.le nx ny hnx hny]
  change (rectangleMeasure L).real Kᶜ ≤ _
  rw [measureReal_compl hKm, htotal, harea]
  have he1 : 2*L-(nx:ℝ)*h ≤ h := by linarith
  have he2 : Real.pi-2*δ-(ny:ℝ)*h ≤ h := by linarith
  have hyπ : (ny:ℝ)*h ≤ Real.pi := by linarith
  calc
    _ = 4*L*δ + (2*L-(nx:ℝ)*h)*((ny:ℝ)*h) +
        2*L*(Real.pi-2*δ-(ny:ℝ)*h) := by ring
    _ ≤ 4*L*δ + h*((ny:ℝ)*h) + 2*L*h :=
      add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right he1 hm0) _)
        (mul_le_mul_of_nonneg_left he2 (by positivity))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hyπ hh.le]

/-- A fixed square mesh gives a quantitative majority-region
approximation from a genuine straight frontier cover of the interior
strip. The weighted lengths are those of the original, unclipped edges,
and the omitted area is measured in the original rectangle. -/
theorem meshSquare_gridError_le {ι : Type*} (L δ h m : ℝ)
    (hL : 0 < L) (hδ : 0 ≤ δ) (hh : 0 < h) (hx : h < 2*L)
    (hy : h < Real.pi-2*δ) (hm : 0 < m)
    (E : Set (ℝ × ℝ)) (hE : MeasurableSet E)
    (edges : Finset ι) (p q : ι → ℝ × ℝ) (w : ℝ × ℝ → ℝ)
    (hcover : frontier E ∩ (Icc (-L) L ×ˢ Icc δ (Real.pi-δ)) ⊆
      ⋃ i ∈ edges, segment ℝ (p i) (q i))
    (hw : ∀ i ∈ edges, IntegrableOn (fun t : ℝ ↦ w ((1-t) • p i+t • q i)) (Icc (0:ℝ) 1))
    (hnonneg : ∀ i ∈ edges, ∀ z ∈ segment ℝ (p i) (q i), 0 ≤ w z)
    (hmin : ∀ z ∈ Icc (-L) L ×ˢ Icc δ (Real.pi-δ), m ≤ w z) :
    gridError (rectangleMeasure L)
      (meshIndices (meshCount (2*L) h) (meshCount (Real.pi-2*δ) h))
      (meshSquare L δ h) E ≤
      4*L*δ + h*(Real.pi+2*L) + (8*h/m) * ∑ i ∈ edges, weightedSegmentLength w (p i) (q i) := by
  let nx := meshCount (2*L) h
  let ny := meshCount (Real.pi-2*δ) h
  let s := meshIndices nx ny
  let a (i : ℕ × ℕ) := -L+(i.1:ℝ)*h
  let b (i : ℕ × ℕ) := δ+(i.2:ℝ)*h
  have hx1 : (nx:ℝ)*h ≤ 2*L := (meshCount_bounds (2*L) h hh hx).2.1
  have hy1 : (ny:ℝ)*h ≤ Real.pi-2*δ := (meshCount_bounds (Real.pi-2*δ) h hh hy).2.1
  have hCell (i : ℕ × ℕ) (hi : i ∈ s) :
      Icc (a i) (a i+h) ×ˢ Icc (b i) (b i+h) ⊆ Icc (-L) L ×ˢ Icc δ (Real.pi-δ) :=
    meshSquare_subset L δ h hh.le nx ny hx1 hy1 hi
  have hRect (i : ℕ × ℕ) (hi : i ∈ s) :
      Icc (a i) (a i+h) ×ˢ Icc (b i) (b i+h) ⊆ Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi := by
    intro z hz
    have hz' := hCell i hi hz
    exact ⟨hz'.1,hδ.trans hz'.2.1,hz'.2.2.trans (by linarith)⟩
  have hcov : frontier E ∩ (⋃ j ∈ s, Icc (a j) (a j+h) ×ˢ Icc (b j) (b j+h)) ⊆
      ⋃ i ∈ edges, segment ℝ (p i) (q i) := by
    intro z hz
    obtain ⟨j,hj,hzj⟩ := Set.mem_iUnion₂.mp hz.2
    exact hcover ⟨hz.1,hCell j hj hzj⟩
  have hbound := squareGrid_majority_sum_le_weightedCover s a b h 4 m hh hm
      (meshSquare_multiplicity L δ h hh nx ny) E hE edges p q hcov w hw hnonneg
      (fun _ _ j hj z _ hz ↦ hmin z (hCell j hj hz))
  have heq : (∑ j ∈ s, cellMinorityArea (rectangleMeasure L) E (meshSquare L δ h j))
      = ∑ j ∈ s, squareMajorityError (a j) (b j) h (E.indicator (fun _ ↦ (1:ℝ))) :=
    Finset.sum_congr rfl fun j hj ↦ cellMinorityArea_eq_square L (a j) (b j) h E hE (hRect j hj)
  have hsum : (∑ j ∈ s, squareMajorityError (a j) (b j) h (E.indicator (fun _ ↦ (1:ℝ))))
      ≤ (8*h/m)*∑ i ∈ edges, weightedSegmentLength w (p i) (q i) := by
    have h' : m * (∑ j ∈ s, squareMajorityError (a j) (b j) h
        (E.indicator (fun _ ↦ (1:ℝ)))) ≤
        m * ((8*h/m) * ∑ i ∈ edges, weightedSegmentLength w (p i) (q i)) := by
      calc
        _ ≤ 2*h*4 * ∑ i ∈ edges, weightedSegmentLength w (p i) (q i) := hbound
        _ = _ := by field_simp; ring
    exact le_of_mul_le_mul_left h' hm
  change gridError (rectangleMeasure L) s (meshSquare L δ h) E ≤ _
  unfold gridError
  rw [heq]
  exact add_le_add (meshSquare_omitted_area L δ h hL hδ hh hx hy) hsum

/-- Compactness on the true space of measurable two-colour regions
from finite straight-segment frontier covers of its regular sublevels.

The weight must be bounded below by a positive constant on each
interior strip; the constant may depend on the strip. For every regular
colouring the chosen representative must have actual frontier covered
there by edges whose original weighted integrals are bounded by its
cost. This representative hypothesis is existential, since altering
a region on a null set can change its topological frontier. No claim
about approximating curvilinear regions by these straight covers or
about the identification of the cost with a given perimeter is made
without that geometric hypothesis. -/
theorem rectangle_relaxedCost_sublevel_compact_of_weightedSegmentCovers
    (L : ℝ) (hL : 0 < L) (A : Set (Coloring (rectangleMeasure L)))
    (P : Coloring (rectangleMeasure L) → ℝ≥0∞) {c C : ℝ≥0∞} (hc : c < C) (hC : C < ⊤)
    (w : ℝ × ℝ → ℝ)
    (hweight : ∀ δ : ℝ, 0 < δ → 2*δ < Real.pi →
      ∃ m : ℝ, 0 < m ∧ ∀ z ∈ Icc (-L) L ×ˢ Icc δ (Real.pi-δ), m ≤ w z)
    (hgeom : ∀ δ : ℝ, 0 < δ → 2*δ < Real.pi → ∀ x ∈ A, P x ≤ C →
      ∃ (E : Set (ℝ × ℝ)) (hE : MeasurableSet E), ofRegion (rectangleMeasure L) E hE = x ∧
        ∃ (edges : Finset ℕ) (p q : ℕ → ℝ × ℝ),
          frontier E ∩ (Icc (-L) L ×ˢ Icc δ (Real.pi-δ)) ⊆
            (⋃ i ∈ edges, segment ℝ (p i) (q i)) ∧
          (∀ i ∈ edges, IntegrableOn (fun t : ℝ ↦ w ((1-t) • p i+t • q i)) (Icc (0:ℝ) 1)) ∧
          (∀ i ∈ edges, ∀ z ∈ segment ℝ (p i) (q i), 0 ≤ w z) ∧
          ∑ i ∈ edges, weightedSegmentLength w (p i) (q i) ≤ (P x).toReal) :
    IsCompact {x | relaxedCost A P x ≤ c} := by
  apply relaxedCost_sublevel_compact A P hc
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  let δ := min (Real.pi/4) (ε/(16*L))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδπ : 2*δ < Real.pi := by
    have hle : δ ≤ Real.pi/4 := min_le_left _ _
    linarith [Real.pi_pos]
  have hδε : 4*L*δ ≤ ε/4 := by
    have hle : δ ≤ ε/(16*L) := min_le_right _ _
    have h := (le_div_iff₀ (by positivity : 0 < 16*L)).mp hle
    linarith
  obtain ⟨m,hm,hmin⟩ := hweight δ hδ hδπ
  let B := Real.pi+2*L+8*C.toReal/m
  have hB : 0 < B := by
    unfold B
    positivity
  let h := min (min L ((Real.pi-2*δ)/2)) (ε/(4*B))
  have hh : 0 < h := lt_min (lt_min hL (by linarith)) (by positivity)
  have hh0 : h ≤ L := (min_le_left _ _).trans (min_le_left _ _)
  have hh1 : h ≤ (Real.pi-2*δ)/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hx : h < 2*L := by linarith
  have hy : h < Real.pi-2*δ := by linarith
  have hhε : h*B ≤ ε/4 := by
    have hle : h ≤ ε/(4*B) := min_le_right _ _
    have h' := (le_div_iff₀ (by positivity : 0 < 4*B)).mp hle
    linarith
  let s := meshIndices (meshCount (2*L) h) (meshCount (Real.pi-2*δ) h)
  let center (F : Finset (ℕ × ℕ)) :=
    ofRegion (rectangleMeasure L) (gridUnion F (meshSquare L δ h))
      (measurableSet_gridUnion F (meshSquare L δ h) (measurableSet_meshSquare L δ h))
  refine ⟨center '' (↑(s.powerset) : Set (Finset (ℕ × ℕ))), s.powerset.finite_toSet.image _, ?_⟩
  intro x hx'
  obtain ⟨E,hE,he,edges,p,q,hcov,hw,hnonneg,hcost⟩ := hgeom δ hδ hδπ x hx'.1 hx'.2
  obtain ⟨F,hF,hdist⟩ := exists_grid_majority (rectangleMeasure L) s (meshSquare L δ h)
    (measurableSet_meshSquare L δ h) E hE
  refine Set.mem_iUnion₂.mpr ⟨center F, ⟨F,Finset.mem_powerset.mpr hF,rfl⟩, ?_⟩
  change dist x (center F) < ε
  rw [← he]
  apply hdist.trans_lt
  have hcostC : (∑ i ∈ edges, weightedSegmentLength w (p i) (q i)) ≤ C.toReal :=
    hcost.trans (ENNReal.toReal_mono hC.ne hx'.2)
  calc
    gridError (rectangleMeasure L) s (meshSquare L δ h) E
      ≤ 4*L*δ + h*(Real.pi+2*L) +
          (8*h/m)*∑ i ∈ edges, weightedSegmentLength w (p i) (q i) :=
        meshSquare_gridError_le L δ h m hL hδ.le hh hx hy hm E hE edges p q w hcov hw hnonneg hmin
    _ ≤ 4*L*δ + h*(Real.pi+2*L) + (8*h/m)*C.toReal :=
        add_le_add_right (mul_le_mul_of_nonneg_left hcostC (by positivity)) _
    _ = 4*L*δ + h*B := by unfold B; ring
    _ ≤ ε/4 + ε/4 := add_le_add hδε hhε
    _ < ε := by linarith

end TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

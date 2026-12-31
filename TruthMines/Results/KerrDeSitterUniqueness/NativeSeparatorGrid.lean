module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorRelaxation
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorSlicing
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite grid approximation in the true region metric

Choose the majority colour in each measurable grid cell. The union of
the selected cells is an actual measurable region, with error at most
the sum of the minority areas and the measure omitted by the cells.
This bound even allows overlaps of cells, including common edges of
closed squares. Finite grids therefore give finite metric nets when the
geometric estimate is uniform over a family of colourings.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set Filter Classical
open scoped ENNReal Topology BigOperators symmDiff
noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

variable {α ι : Type*} [MeasurableSpace α]

/-- The actual union of a finite collection of measurable grid cells. -/
def gridUnion (s : Finset ι) (cells : ι → Set α) : Set α :=
  ⋃ i ∈ s, cells i

theorem measurableSet_gridUnion (s : Finset ι) (cells : ι → Set α)
    (hm : ∀ i, MeasurableSet (cells i)) :
    MeasurableSet (gridUnion s cells) := by
  exact s.measurableSet_biUnion fun i _ ↦ hm i

variable (μ : Measure α) [IsFiniteMeasure μ]

/-- The real area of the minority colour in one measurable cell. -/
def cellMinorityArea (E C : Set α) : ℝ :=
  min (μ.real (C ∩ E)) (μ.real (C \ E))

/-- Total majority-cell error allowance, including everything outside
the covered cells. This term accounts for omitted polar strips and
boundary strips in a rectangular grid. -/
def gridError (s : Finset ι) (cells : ι → Set α) (E : Set α) : ℝ :=
  μ.real (gridUnion s cells)ᶜ + ∑ i ∈ s, cellMinorityArea μ E (cells i)

/-- Choose the true majority colour in every cell. In the native
symmetric-difference metric, the resulting measurable region lies
within the sum of the individual minority areas and the uncovered area. -/
theorem exists_grid_majority (s : Finset ι) (cells : ι → Set α)
    (hm : ∀ i, MeasurableSet (cells i)) (E : Set α) (hE : MeasurableSet E) :
    ∃ F ⊆ s,
      dist (ofRegion μ E hE) (ofRegion μ (gridUnion F cells) (measurableSet_gridUnion F cells hm))
        ≤ gridError μ s cells E := by
  classical
  let F := s.filter fun i ↦ μ.real (cells i \ E) ≤ μ.real (cells i ∩ E)
  have hF : F ⊆ s := Finset.filter_subset _ _
  let err (i : ι) := if i ∈ F then cells i \ E else cells i ∩ E
  have he (i : ι) (hi : i ∈ s) : μ.real (err i) = cellMinorityArea μ E (cells i) := by
    by_cases hf : i ∈ F
    · have hle := (Finset.mem_filter.mp hf).2
      simp [err, hf, cellMinorityArea, min_eq_right hle]
    · have hle : μ.real (cells i ∩ E) ≤ μ.real (cells i \ E) := by
        apply le_of_lt
        exact lt_of_not_ge (fun h ↦ hf (Finset.mem_filter.mpr ⟨hi,h⟩))
      simp [err, hf, cellMinorityArea, min_eq_left hle]
  have hsubset : E ∆ gridUnion F cells ⊆ (gridUnion s cells)ᶜ ∪ gridUnion s err := by
    intro x hx
    have hx' : (x ∈ E ∧ x ∉ gridUnion F cells) ∨ (x ∈ gridUnion F cells ∧ x ∉ E) := by
      exact Set.mem_symmDiff.mp hx
    rcases hx' with ⟨hxE,hxF⟩ | ⟨hxF,hxE⟩
    · by_cases hcov : x ∈ gridUnion s cells
      · right
        obtain ⟨i,hi,hci⟩ := Set.mem_iUnion₂.mp hcov
        have hn : i ∉ F := fun h ↦ hxF (Set.mem_iUnion₂.mpr ⟨i,h,hci⟩)
        exact Set.mem_iUnion₂.mpr ⟨i,hi, by simp [err, hn, hci, hxE]⟩
      · exact Or.inl hcov
    · right
      obtain ⟨i,hi,hci⟩ := Set.mem_iUnion₂.mp hxF
      exact Set.mem_iUnion₂.mpr ⟨i,hF hi, by simp [err, hi, hci, hxE]⟩
  refine ⟨F,hF,?_⟩
  rw [dist_ofRegion]
  change μ.real (E ∆ gridUnion F cells) ≤ gridError μ s cells E
  calc
    _ ≤ μ.real ((gridUnion s cells)ᶜ ∪ gridUnion s err) := measureReal_mono hsubset
    _ ≤ μ.real (gridUnion s cells)ᶜ + μ.real (gridUnion s err) := measureReal_union_le _ _
    _ ≤ μ.real (gridUnion s cells)ᶜ + ∑ i ∈ s, μ.real (err i) :=
      add_le_add le_rfl (measureReal_biUnion_finset_le (μ := μ) s err)
    _ = _ := by
      unfold gridError
      rw [Finset.sum_congr rfl he]

/-- The metric finite-net argument for a family of actual measurable
colourings. Each positive tolerance may use a different finite grid;
the error estimate must hold uniformly on the given family. -/
theorem coloring_totallyBounded_of_grid (K : Set (Coloring μ))
    (hgrid : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (cells : Fin n → Set α) (_ : ∀ i, MeasurableSet (cells i)),
        ∀ E : Set α, ∀ hE : MeasurableSet E, ofRegion μ E hE ∈ K →
          gridError μ Finset.univ cells E < ε) :
    TotallyBounded K := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨n,cells,hm,hbound⟩ := hgrid ε hε
  let center (F : Finset (Fin n)) :=
    ofRegion μ (gridUnion F cells) (measurableSet_gridUnion F cells hm)
  refine ⟨Set.range center, Set.finite_range _, ?_⟩
  intro x hx
  obtain ⟨E,hE,hxE⟩ := exists_region μ x
  have hE' : ofRegion μ E hE ∈ K := hxE.symm ▸ hx
  obtain ⟨F,_,hF⟩ := exists_grid_majority μ Finset.univ cells hm E hE
  refine Set.mem_iUnion₂.mpr ⟨center F, ⟨F,rfl⟩, ?_⟩
  change dist x (center F) < ε
  rw [← hxE]
  exact hF.trans_lt (hbound E hE hE')

/-- A uniform geometric grid approximation of the regular sublevels
therefore proves compactness of the relaxed smaller sublevel without
any assumption that the relaxed sublevel itself is already compact. -/
theorem relaxedCost_sublevel_compact_of_grid (A : Set (Coloring μ))
    (P : Coloring μ → ℝ≥0∞) {c C : ℝ≥0∞} (hc : c < C)
    (hgrid : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (cells : Fin n → Set α) (_ : ∀ i, MeasurableSet (cells i)),
        ∀ E : Set α, ∀ hE : MeasurableSet E,
          ofRegion μ E hE ∈ A → P (ofRegion μ E hE) ≤ C →
            gridError μ Finset.univ cells E < ε) :
    IsCompact {x | relaxedCost A P x ≤ c} := by
  apply relaxedCost_sublevel_compact A P hc
  apply coloring_totallyBounded_of_grid μ
  intro ε hε
  obtain ⟨n,cells,hm,hb⟩ := hgrid ε hε
  exact ⟨n,cells,hm,fun E hE hmem ↦ hb E hE hmem.1 hmem.2⟩

/-- On any actual grid square contained in the separator rectangle the
minority area under the restricted rectangle measure equals the true
square minority area proved by slicing. -/
theorem cellMinorityArea_eq_square (L a b h : ℝ) (E : Set (ℝ × ℝ))
    (hE : MeasurableSet E)
    (hsub : Icc a (a+h) ×ˢ Icc b (b+h) ⊆ Icc (-L) L ×ˢ Icc (0 : ℝ) Real.pi) :
    cellMinorityArea (rectangleMeasure L) E (Icc a (a+h) ×ˢ Icc b (b+h)) =
      squareMajorityError a b h (E.indicator (fun _ ↦ (1 : ℝ))) := by
  let C : Set (ℝ × ℝ) := Icc a (a+h) ×ˢ Icc b (b+h)
  let R : Set (ℝ × ℝ) := Icc (-L) L ×ˢ Icc (0 : ℝ) Real.pi
  have hmC : MeasurableSet C := measurableSet_Icc.prod measurableSet_Icc
  have hmeasure (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
      (rectangleMeasure L).real (C ∩ S) = (squareMeasure a b h).real S := by
    simp only [rectangleMeasure, squareMeasure, measureReal_def]
    rw [Measure.restrict_apply (hmC.inter hS), Measure.restrict_apply hS]
    change (volume ((C ∩ S) ∩ R)).toReal = (volume (S ∩ C)).toReal
    have hh : (C ∩ S) ∩ R = S ∩ C := by
      ext x
      simp only [Set.mem_inter_iff]
      constructor
      · exact fun h ↦ ⟨h.1.2,h.1.1⟩
      · exact fun h ↦ ⟨⟨h.2,h.1⟩, hsub h.2⟩
    rw [hh]
  rw [squareMajorityError_indicator _ _ _ _ hE]
  change min ((rectangleMeasure L).real (C ∩ E)) ((rectangleMeasure L).real (C \ E)) = _
  rw [hmeasure E hE]
  exact congrArg (min ((squareMeasure a b h).real E)) (hmeasure Eᶜ hE.compl)

/-- The area omitted by cutting away both polar strips of width δ is
exactly their combined rectangular area. This bound is independent
of the colouring and of the weight, as required in the L¹ metric. -/
theorem rectangle_polar_strip_area (L δ : ℝ) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hδ' : 2*δ ≤ Real.pi) :
    (rectangleMeasure L).real (Icc (-L) L ×ˢ Icc δ (Real.pi-δ))ᶜ = 4*L*δ := by
  let R : Set (ℝ × ℝ) := Icc (-L) L ×ˢ Icc (0 : ℝ) Real.pi
  let K : Set (ℝ × ℝ) := Icc (-L) L ×ˢ Icc δ (Real.pi-δ)
  have hKm : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hKR : K ⊆ R := by
    intro p hp
    exact ⟨hp.1, hδ.trans hp.2.1, hp.2.2.trans (by linarith)⟩
  have htotal : (rectangleMeasure L).real univ = 2*L*Real.pi := by
    rw [measureReal_def, rectangleMeasure, Measure.restrict_apply_univ]
    change (((volume : Measure ℝ).prod volume) (Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi)).toReal = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ L - -L),
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - 0)]
    ring
  have hcore : (rectangleMeasure L).real K = 2*L*(Real.pi-2*δ) := by
    rw [measureReal_def, rectangleMeasure, Measure.restrict_apply hKm, inter_eq_left.mpr hKR]
    change (((volume : Measure ℝ).prod volume) (Icc (-L) L ×ˢ Icc δ (Real.pi-δ))).toReal = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ L - -L),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ Real.pi - δ - δ)]
    ring
  change (rectangleMeasure L).real Kᶜ = _
  rw [measureReal_compl hKm, htotal, hcore]
  ring

/-- The compactness implication for genuine square grids in the actual
rectangle. The uniform error assumption is exactly the geometric
sum of the true square majority errors and omitted area; the
finite-net argument and relaxation are discharged by the earlier
theorems. -/
theorem rectangle_relaxedCost_sublevel_compact_of_squareGrids (L : ℝ)
    (A : Set (Coloring (rectangleMeasure L))) (P : Coloring (rectangleMeasure L) → ℝ≥0∞)
    {c C : ℝ≥0∞} (hc : c < C)
    (hgrid : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (h : ℝ) (a b : Fin n → ℝ), 0 < h ∧
        (∀ i, Icc (a i) (a i+h) ×ˢ Icc (b i) (b i+h) ⊆ Icc (-L) L ×ˢ Icc (0 : ℝ) Real.pi) ∧
        ∀ E : Set (ℝ × ℝ), ∀ hE : MeasurableSet E,
          ofRegion (rectangleMeasure L) E hE ∈ A → P (ofRegion (rectangleMeasure L) E hE) ≤ C →
            (rectangleMeasure L).real
              (gridUnion Finset.univ (fun i ↦ Icc (a i) (a i+h) ×ˢ Icc (b i) (b i+h)))ᶜ +
              ∑ i, squareMajorityError (a i) (b i) h (E.indicator (fun _ ↦ (1:ℝ))) < ε) :
    IsCompact {x | relaxedCost A P x ≤ c} := by
  apply relaxedCost_sublevel_compact_of_grid (rectangleMeasure L) A P hc
  intro ε hε
  obtain ⟨n,h,a,b,_,hsub,hb⟩ := hgrid ε hε
  let cells (i : Fin n) := Icc (a i) (a i+h) ×ˢ Icc (b i) (b i+h)
  refine ⟨n,cells,fun _ ↦ measurableSet_Icc.prod measurableSet_Icc, ?_⟩
  intro E hE hA hP
  unfold gridError
  have heq : (∑ i, cellMinorityArea (rectangleMeasure L) E (cells i)) =
      ∑ i, squareMajorityError (a i) (b i) h (E.indicator (fun _ ↦ (1:ℝ))) :=
    Finset.sum_congr rfl fun i _ ↦ cellMinorityArea_eq_square L (a i) (b i) h E hE (hsub i)
  rw [heq]
  exact hb E hE hA hP

end TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

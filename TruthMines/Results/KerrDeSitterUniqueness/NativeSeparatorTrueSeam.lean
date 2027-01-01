module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorSweepCost
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Compactness.Compact
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Filter.Finite

/-!
# True seam localization and generic finite intersections of arcs

New patch interfaces can occur on the patch-cell frontier only where
the two colours fail to agree locally. The one-dimensional Jacobian
inequality shows that each C¹ arc has a null set of critical coordinate
values. At a noncritical value its compact coordinate fibre is finite.
This supplies the geometric good-shift condition for the translated
grid averaging, without assuming that arbitrary levels are regular.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set Filter Classical
open scoped ENNReal Topology BigOperators symmDiff
noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

variable {α : Type*} [TopologicalSpace α]

/-- Away from the closure of the colour disagreement, a new
patch-frontier point must already be on the old frontier. -/
theorem frontier_patchRegion_of_not_mem_disagreement_closure (E F C : Set α) {z : α}
    (hz : z ∈ frontier (patchRegion E F C)) (hdis : z ∉ closure (E ∆ F)) :
    z ∈ frontier E := by
  by_contra hn
  have hlocal : z ∈ interior (E ∆ F)ᶜ := by rwa [interior_compl]
  have hcases : z ∈ interior E ∪ interior Eᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact hn
  rcases hcases with hE | hE
  · let U := interior E ∩ interior (E ∆ F)ᶜ
    have hUopen : IsOpen U := isOpen_interior.inter isOpen_interior
    have hUsub : U ⊆ patchRegion E F C := by
      intro x hx
      have hxE : x ∈ E := interior_subset hx.1
      have hxdis : x ∉ E ∆ F := interior_subset hx.2
      have hxF : x ∈ F := by
        by_contra h
        exact hxdis (Set.mem_symmDiff.mpr (Or.inl ⟨hxE,h⟩))
      by_cases hc : x ∈ C
      · exact Or.inr ⟨hxF,hc⟩
      · exact Or.inl ⟨hxE,hc⟩
    have hzin : z ∈ interior (patchRegion E F C) :=
      (hUopen.subset_interior_iff.mpr hUsub) ⟨hE,hlocal⟩
    exact hz.2 hzin
  · let U := interior Eᶜ ∩ interior (E ∆ F)ᶜ
    have hUopen : IsOpen U := isOpen_interior.inter isOpen_interior
    have hUsub : U ⊆ (patchRegion E F C)ᶜ := by
      intro x hx
      have hxE : x ∉ E := interior_subset hx.1
      have hxdis : x ∉ E ∆ F := interior_subset hx.2
      have hxF : x ∉ F := fun h ↦ hxdis (Set.mem_symmDiff.mpr (Or.inr ⟨h,hxE⟩))
      intro hxP
      rcases hxP with h | h
      · exact hxE h.1
      · exact hxF h.1
    have hzin : z ∈ interior (patchRegion E F C)ᶜ :=
      (hUopen.subset_interior_iff.mpr hUsub) ⟨hE,hlocal⟩
    rw [interior_compl] at hzin
    exact hzin hz.1

/-- Refined patching localization: any new interface on the cell
frontier is contained in the closure of the actual disagreement,
unless it is a retained old or new interface. -/
theorem frontier_patchRegion_subset_true_seam (E F C : Set α) :
    frontier (patchRegion E F C) ⊆
      ((frontier E ∩ closure Cᶜ) ∪ (frontier F ∩ closure C)) ∪
        (frontier C ∩ closure (E ∆ F)) := by
  intro z hz
  rcases frontier_patchRegion_subset E F C hz with h | h
  · exact Or.inl h
  · by_cases hdis : z ∈ closure (E ∆ F)
    · exact Or.inr ⟨h,hdis⟩
    · have hE := frontier_patchRegion_of_not_mem_disagreement_closure E F C hz hdis
      have hC : z ∈ closure C ∩ closure Cᶜ := by rw [← frontier_eq_closure_inter_closure]; exact h
      exact Or.inl (Or.inl ⟨hE,hC.2⟩)

/-- Any frontier of the genuine disagreement belongs to one of
the two original frontiers. -/
theorem frontier_symmDiff_subset_frontiers (E F : Set α) :
    frontier (E ∆ F) ⊆ frontier E ∪ frontier F := by
  intro z hz
  change z ∈ frontier ((E ∩ Fᶜ) ∪ (F ∩ Eᶜ)) at hz
  rcases frontier_union_subset (E ∩ Fᶜ) (F ∩ Eᶜ) hz with h | h
  · rcases frontier_inter_subset E Fᶜ h.1 with h' | h'
    · exact Or.inl h'.1
    · exact Or.inr (by simpa using h'.2)
  · rcases frontier_inter_subset F Eᶜ h.2 with h' | h'
    · exact Or.inr h'.1
    · exact Or.inl (by simpa using h'.2)

theorem closure_symmDiff_subset_disagreement_and_frontiers (E F : Set α) :
    closure (E ∆ F) ⊆ ((E ∆ F) ∪ frontier E) ∪ frontier F := by
  intro z hz
  by_cases h : z ∈ E ∆ F
  · exact Or.inl (Or.inl h)
  · have hf : z ∈ frontier (E ∆ F) := ⟨hz,fun h' ↦ h (interior_subset h')⟩
    rcases frontier_symmDiff_subset_frontiers E F hf with hE | hF
    · exact Or.inl (Or.inr hE)
    · exact Or.inr hF

/-- The critical parameter subset of a differentiable real
coordinate on the unit interval. -/
def criticalParameters (v : ℝ → ℝ) : Set ℝ :=
  Icc 0 1 ∩ v ⁻¹' {0}

/-- The actual critical coordinate values. -/
def criticalValues (f v : ℝ → ℝ) : Set ℝ :=
  f '' criticalParameters v

theorem criticalParameters_compact (v : ℝ → ℝ) (hv : ContinuousOn v (Icc 0 1)) :
    IsCompact (criticalParameters v) :=
  isCompact_Icc.of_isClosed_subset
    (hv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left

/-- Critical values have Lebesgue measure zero by the true
non-injective Jacobian upper estimate on the critical parameter set. -/
theorem criticalValues_measure_zero (f v : ℝ → ℝ) (hv : ContinuousOn v (Icc 0 1))
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (v t) (Icc 0 1) t) :
    (volume : Measure ℝ) (criticalValues f v) = 0 := by
  let C := criticalParameters v
  have hC : MeasurableSet C := (criticalParameters_compact v hv).measurableSet
  have hsub : C ⊆ Icc (0:ℝ) 1 := inter_subset_left
  have h := addHaar_image_le_lintegral_abs_det_fderiv (volume : Measure ℝ) hC
    (fun t ht ↦ ((hd t (hsub ht)).mono hsub).hasFDerivWithinAt)
  simp only [ContinuousLinearMap.det_toSpanSingleton] at h
  have hzero : (∫⁻ t in C, ENNReal.ofReal |v t|) = 0 := by
    calc
      _ = ∫⁻ _ in C, (0:ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hC] with t ht
        have he : v t = 0 := ht.2
        simp [he]
      _ = _ := by simp
  exact le_antisymm (hzero ▸ h) bot_le

/-- Every coordinate fibre over a noncritical level is genuinely
finite. The derivative excludes other fibre points near each point,
so an infinite compact fibre would contain an accumulation point. -/
theorem finite_fiber_of_not_mem_criticalValues (f v : ℝ → ℝ) (hf : Continuous f)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (v t) (Icc 0 1) t)
    (x : ℝ) (hx : x ∉ criticalValues f v) :
    (Icc (0:ℝ) 1 ∩ f ⁻¹' {x}).Finite := by
  let S := Icc (0:ℝ) 1 ∩ f ⁻¹' {x}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  change S.Finite
  by_contra hfin
  obtain ⟨t,ht,hacc⟩ := exists_nhds_ne_inf_principal_neBot hS hfin
  have hvt : v t ≠ 0 := by
    intro h0
    exact hx ⟨t,⟨ht.1,h0⟩,ht.2⟩
  have hne : ∀ᶠ u in 𝓝[Icc (0:ℝ) 1 \ {t}] t, f u ≠ x :=
    (hd t ht.1).eventually_ne hvt
  have hsub : S \ {t} ⊆ Icc (0:ℝ) 1 \ {t} := fun u hu ↦ ⟨hu.1.1,hu.2⟩
  have hEq : 𝓝[≠] t ⊓ 𝓟 S = 𝓝[S \ {t}] t := by
    rw [nhdsWithin,nhdsWithin,inf_assoc,inf_principal]
    have he : ({t}ᶜ ∩ S) = S \ {t} := by ext u; simp [and_comm]
    rw [he]
  let _ : NeBot (𝓝[S \ {t}] t) := hEq ▸ hacc
  have hne' := hne.filter_mono (nhdsWithin_mono t hsub)
  have hmem : ∀ᶠ u in 𝓝[S \ {t}] t, u ∈ S \ {t} := self_mem_nhdsWithin
  have heq : ∀ᶠ u in 𝓝[S \ {t}] t, f u = x := hmem.mono fun u hu ↦ hu.1.2
  obtain ⟨u,hu,hu'⟩ := (hne'.and heq).exists
  exact hu hu'

variable {ι : Type*}

/-- A level is good for the vertical grid if it is noncritical for
all arcs in the given genuinely finite frontier family. -/
def goodVerticalLevel (s : Finset ι) (arcs : ι → SeparatorArc) (x : ℝ) : Prop :=
  ∀ i ∈ s, x ∉ criticalValues (arcs i).x (arcs i).dx

def goodHorizontalLevel (s : Finset ι) (arcs : ι → SeparatorArc) (y : ℝ) : Prop :=
  ∀ i ∈ s, y ∉ criticalValues (arcs i).y (arcs i).dy

theorem ae_goodVerticalLevel (s : Finset ι) (arcs : ι → SeparatorArc) :
    ∀ᵐ x ∂(volume : Measure ℝ), goodVerticalLevel s arcs x := by
  unfold goodVerticalLevel
  apply (eventually_all_finset s).mpr
  intro i _
  exact ae_iff.mpr (by
    simpa using (criticalValues_measure_zero (arcs i).x (arcs i).dx
      (arcs i).continuousOn_dx (arcs i).hasDeriv_x))

theorem ae_goodHorizontalLevel (s : Finset ι) (arcs : ι → SeparatorArc) :
    ∀ᵐ y ∂(volume : Measure ℝ), goodHorizontalLevel s arcs y := by
  unfold goodHorizontalLevel
  apply (eventually_all_finset s).mpr
  intro i _
  exact ae_iff.mpr (by
    simpa using (criticalValues_measure_zero (arcs i).y (arcs i).dy
      (arcs i).continuousOn_dy (arcs i).hasDeriv_y))

/-- A true regular-interface cover intersects any good vertical line
in a finite set of points. -/
theorem finite_vertical_section_of_arc_cover (S : Set (ℝ × ℝ)) (s : Finset ι)
    (arcs : ι → SeparatorArc)
    (hcov : S ⊆ ⋃ i ∈ s, (arcs i).point '' Icc (0:ℝ) 1)
    (x : ℝ) (hx : goodVerticalLevel s arcs x) :
    ((fun y : ℝ ↦ (x,y)) ⁻¹' S).Finite := by
  let P (i : ι) := (arcs i).y '' (Icc (0:ℝ) 1 ∩ (arcs i).x ⁻¹' {x})
  have hP (i : ι) (hi : i ∈ s) : (P i).Finite :=
    (finite_fiber_of_not_mem_criticalValues (arcs i).x (arcs i).dx
      (arcs i).continuous_x (arcs i).hasDeriv_x x (hx i hi)).image _
  apply (s.finite_toSet.biUnion hP).subset
  intro y hy
  obtain ⟨i,hi,t,ht,he⟩ := Set.mem_iUnion₂.mp (hcov hy)
  exact Set.mem_iUnion₂.mpr ⟨i,hi,t,⟨ht,congrArg Prod.fst he⟩,congrArg Prod.snd he⟩

theorem finite_horizontal_section_of_arc_cover (S : Set (ℝ × ℝ)) (s : Finset ι)
    (arcs : ι → SeparatorArc)
    (hcov : S ⊆ ⋃ i ∈ s, (arcs i).point '' Icc (0:ℝ) 1)
    (y : ℝ) (hy : goodHorizontalLevel s arcs y) :
    ((fun x : ℝ ↦ (x,y)) ⁻¹' S).Finite := by
  let P (i : ι) := (arcs i).x '' (Icc (0:ℝ) 1 ∩ (arcs i).y ⁻¹' {y})
  have hP (i : ι) (hi : i ∈ s) : (P i).Finite :=
    (finite_fiber_of_not_mem_criticalValues (arcs i).y (arcs i).dy
      (arcs i).continuous_y (arcs i).hasDeriv_y y (hy i hi)).image _
  apply (s.finite_toSet.biUnion hP).subset
  intro x hx
  obtain ⟨i,hi,t,ht,he⟩ := Set.mem_iUnion₂.mp (hcov hx)
  exact Set.mem_iUnion₂.mpr ⟨i,hi,t,⟨ht,congrArg Prod.snd he⟩,congrArg Prod.fst he⟩

/-- A finite translated grid can avoid all a.e. bad coordinate
levels simultaneously. -/
theorem ae_good_translated_levels (Good : ℝ → Prop)
    (hGood : ∀ᵐ x ∂(volume : Measure ℝ), Good x) (a h : ℝ) (n : ℕ) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 h)),
      ∀ i ∈ Finset.range n, Good (t+(a+(i:ℝ)*h)) := by
  apply (eventually_all_finset _).mpr
  intro i _
  exact ae_restrict_of_ae ((quasiMeasurePreserving_add_right (volume : Measure ℝ)
    (a+(i:ℝ)*h)).ae hGood)

/-- The new-seam candidate in the original rectangle; it is the
closure of the actual disagreement before restriction. -/
def rectangleClosureDisagreement (L : ℝ) (E F : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure (E ∆ F) ∩ (Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi)

/-- The old and new frontiers inside the original rectangle. -/
def rectangleInterfaceFrontiers (L : ℝ) (E F : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (frontier E ∪ frontier F) ∩ (Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi)

theorem rectangleClosureDisagreement_subset (L : ℝ) (E F : Set (ℝ × ℝ)) :
    rectangleClosureDisagreement L E F ⊆ rectangleDisagreement L E F ∪
      rectangleInterfaceFrontiers L E F := by
  intro z hz
  rcases closure_symmDiff_subset_disagreement_and_frontiers E F hz.1 with (h | h) | h
  · exact Or.inl ⟨h,hz.2⟩
  · exact Or.inr ⟨Or.inl h,hz.2⟩
  · exact Or.inr ⟨Or.inr h,hz.2⟩

theorem rectangleDisagreement_subset_closureDisagreement (L : ℝ) (E F : Set (ℝ × ℝ)) :
    rectangleDisagreement L E F ⊆ rectangleClosureDisagreement L E F :=
  fun _ hz ↦ ⟨subset_closure hz.1,hz.2⟩

/-- On a vertical grid line whose intersection with the current
regular frontiers is finite, closing the true disagreement does not
change its section almost everywhere. -/
theorem verticalClosureDisagreement_ae (L : ℝ) (E F : Set (ℝ × ℝ)) (x : ℝ)
    (hf : ((fun y : ℝ ↦ (x,y)) ⁻¹' rectangleInterfaceFrontiers L E F).Finite) :
    ∀ᵐ y ∂(volume : Measure ℝ),
      (x,y) ∈ rectangleClosureDisagreement L E F ↔ (x,y) ∈ rectangleDisagreement L E F := by
  have hn : ∀ᵐ y ∂(volume : Measure ℝ), (x,y) ∉ rectangleInterfaceFrontiers L E F :=
    ae_iff.mpr (by
      rw [show {a : ℝ | ¬(x,a) ∉ rectangleInterfaceFrontiers L E F} =
        (fun y : ℝ ↦ (x,y)) ⁻¹' rectangleInterfaceFrontiers L E F by ext a; simp]
      exact hf.measure_zero (volume : Measure ℝ))
  filter_upwards [hn] with y hy
  exact ⟨fun h ↦ (rectangleClosureDisagreement_subset L E F h).resolve_right hy,
    fun h ↦ rectangleDisagreement_subset_closureDisagreement L E F h⟩

theorem horizontalClosureDisagreement_ae (L : ℝ) (E F : Set (ℝ × ℝ)) (y : ℝ)
    (hf : ((fun x : ℝ ↦ (x,y)) ⁻¹' rectangleInterfaceFrontiers L E F).Finite) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      (x,y) ∈ rectangleClosureDisagreement L E F ↔ (x,y) ∈ rectangleDisagreement L E F := by
  have hn : ∀ᵐ x ∂(volume : Measure ℝ), (x,y) ∉ rectangleInterfaceFrontiers L E F :=
    ae_iff.mpr (by
      rw [show {a : ℝ | ¬(a,y) ∉ rectangleInterfaceFrontiers L E F} =
        (fun x : ℝ ↦ (x,y)) ⁻¹' rectangleInterfaceFrontiers L E F by ext a; simp]
      exact hf.measure_zero (volume : Measure ℝ))
  filter_upwards [hn] with x hx
  exact ⟨fun h ↦ (rectangleClosureDisagreement_subset L E F h).resolve_right hx,
    fun h ↦ rectangleDisagreement_subset_closureDisagreement L E F h⟩

/-- Consequently the genuine weighted trace of the closure equals
the weighted trace of the actual disagreement on a good line.
This applies equally to the constant unit weight. -/
theorem weightedVerticalClosureDisagreement_eq (L : ℝ) (E F : Set (ℝ × ℝ)) (x : ℝ)
    (hf : ((fun y : ℝ ↦ (x,y)) ⁻¹' rectangleInterfaceFrontiers L E F).Finite)
    (w : ℝ × ℝ → ℝ) :
    weightedVerticalTrace (rectangleClosureDisagreement L E F) w x =
      weightedVerticalTrace (rectangleDisagreement L E F) w x := by
  unfold weightedVerticalTrace
  apply integral_congr_ae
  filter_upwards [verticalClosureDisagreement_ae L E F x hf] with y hy
  by_cases h : (x,y) ∈ rectangleDisagreement L E F
  · simp [h,hy.mpr h]
  · have h' : (x,y) ∉ rectangleClosureDisagreement L E F := fun h' ↦ h (hy.mp h')
    simp [h,h']

theorem weightedHorizontalClosureDisagreement_eq (L : ℝ) (E F : Set (ℝ × ℝ)) (y : ℝ)
    (hf : ((fun x : ℝ ↦ (x,y)) ⁻¹' rectangleInterfaceFrontiers L E F).Finite)
    (w : ℝ × ℝ → ℝ) :
    weightedHorizontalTrace (rectangleClosureDisagreement L E F) w y =
      weightedHorizontalTrace (rectangleDisagreement L E F) w y := by
  unfold weightedHorizontalTrace
  apply integral_congr_ae
  filter_upwards [horizontalClosureDisagreement_ae L E F y hf] with x hx
  by_cases h : (x,y) ∈ rectangleDisagreement L E F
  · simp [h,hx.mpr h]
  · have h' : (x,y) ∉ rectangleClosureDisagreement L E F := fun h' ↦ h (hx.mp h')
    simp [h,h']

/-- Select a genuine translated grid all of whose lines have finite
intersections with the two actual regular frontiers. The weighted
trace sum of the true new-seam candidate is then at most 4M times the
native distance divided by the mesh size. This combines the Fubini
selection with the actual finite C¹ interface cover. It does not
replace the definition of regular perimeter by a cover cost. -/
theorem exists_translated_grid_true_seam_bound (L h : ℝ) (hh : 0 < h)
    (E F : Set (ℝ × ℝ)) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (s : Finset ι) (arcs : ι → SeparatorArc)
    (hcov : rectangleInterfaceFrontiers L E F ⊆ ⋃ i ∈ s, (arcs i).point '' Icc (0:ℝ) 1)
    (w : ℝ × ℝ → ℝ) (hw : Continuous w) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi, w z ≤ M) :
    ∃ tx ∈ Ioo (0:ℝ) h, ∃ ty ∈ Ioo (0:ℝ) h,
      (∀ i ∈ Finset.range (meshCount (2*L) h+1),
        ((fun y : ℝ ↦ (tx+(-L+(i:ℝ)*h),y)) ⁻¹' rectangleInterfaceFrontiers L E F).Finite) ∧
      (∀ j ∈ Finset.range (meshCount Real.pi h+1),
        ((fun x : ℝ ↦ (x,ty+(0+(j:ℝ)*h))) ⁻¹' rectangleInterfaceFrontiers L E F).Finite) ∧
      translatedTraceSum (weightedVerticalTrace (rectangleClosureDisagreement L E F) w) (-L) h
          (meshCount (2*L) h+1) tx +
      translatedTraceSum (weightedHorizontalTrace (rectangleClosureDisagreement L E F) w) 0 h
          (meshCount Real.pi h+1) ty ≤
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
  have hFX (i : ℕ) (hi : i ∈ Finset.range nx) :
      ((fun y : ℝ ↦ (tx+(-L+(i:ℝ)*h),y)) ⁻¹' rectangleInterfaceFrontiers L E F).Finite :=
    finite_vertical_section_of_arc_cover _ s arcs hcov _ (hx i hi)
  have hFY (j : ℕ) (hj : j ∈ Finset.range ny) :
      ((fun x : ℝ ↦ (x,ty+(0+(j:ℝ)*h))) ⁻¹' rectangleInterfaceFrontiers L E F).Finite :=
    finite_horizontal_section_of_arc_cover _ s arcs hcov _ (hy j hj)
  refine ⟨tx,htx,ty,hty,hFX,hFY,?_⟩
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

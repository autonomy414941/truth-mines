module

public import TruthMines.Core.Geometry.Lorentzian.MGHD.CauchyCover

/-!
# Gluing two globally hyperbolic developments along a common subdevelopment

Given `D₁ D₂ : GHDevelopment a V` and a common globally hyperbolic subdevelopment
`C : CommonSubdev D₁ D₂`, we form the topological quotient
`GluedSpace C := Quotient (glueSetoid C)` identifying `x ∈ C.map.source` with
`C.map x ∈ C.map.target`. When `GluedSpace C` is Hausdorff, it inherits a
smooth second-countable connected manifold structure, a smooth Lorentzian vacuum
metric, a continuous (in fact smooth) time orientation, a marked initial slice,
and—via `gh_of_cauchy_cover` and `CommonSubdev.mem_chronological_iff`—a full
`GHDevelopment` structure receiving Cauchy-fixing embeddings from both `D₁` and
`D₂`.
-/

@[expose] public section

open Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

noncomputable section
set_option autoImplicit false

universe uM uX uS uV

section GlueQuotient

variable {X : Type uX} {S : Type uS}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S]
  {a : VacuumInitialData X S}
  {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]
  {D₁ D₂ : GHDevelopment.{uM, uX, uS, uV} a V}

/-- Explicit equivalence relation on `D₁.M ⊕ D₂.M` identifying `x ∈ C.map.source`
with `C.map x ∈ C.map.target`. -/
def glueRel (C : CommonSubdev D₁ D₂) : D₁.M ⊕ D₂.M → D₁.M ⊕ D₂.M → Prop
  | .inl x, .inl x' => x = x'
  | .inr y, .inr y' => y = y'
  | .inl x, .inr y => x ∈ C.map.source ∧ C.map x = y
  | .inr y, .inl x => x ∈ C.map.source ∧ C.map x = y

/-- Setoid associated to `glueRel C`. -/
def glueSetoid (C : CommonSubdev D₁ D₂) : Setoid (D₁.M ⊕ D₂.M) where
  r := glueRel C
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (x | y) <;> rfl
    · rintro (x | y) (x' | y') h
      · exact h.symm
      · exact h
      · exact h
      · exact h.symm
    · rintro (x₁ | y₁) (x₂ | y₂) (x₃ | y₃) h12 h23
      · exact h12.trans h23
      · exact h12 ▸ h23
      · exact C.map.injOn h12.1 h23.1 (h12.2.trans h23.2.symm)
      · exact ⟨h12.1, h12.2.trans h23⟩
      · exact h23 ▸ h12
      · exact h12.2.symm.trans h23.2
      · exact h12.symm ▸ h23
      · exact h12.trans h23

/-- Quotient manifold candidate obtained by gluing `D₁.M` and `D₂.M` along `C`. -/
def GluedSpace (C : CommonSubdev D₁ D₂) : Type uM :=
  Quotient (glueSetoid C)

instance (C : CommonSubdev D₁ D₂) : TopologicalSpace (GluedSpace C) :=
  inferInstanceAs (TopologicalSpace (Quotient (glueSetoid C)))

/-- Canonical inclusion of `D₁.M` into `GluedSpace C`. -/
def CommonSubdev.inl (C : CommonSubdev D₁ D₂) (x : D₁.M) : GluedSpace C :=
  Quotient.mk (glueSetoid C) (.inl x)

/-- Canonical inclusion of `D₂.M` into `GluedSpace C`. -/
def CommonSubdev.inr (C : CommonSubdev D₁ D₂) (y : D₂.M) : GluedSpace C :=
  Quotient.mk (glueSetoid C) (.inr y)

theorem CommonSubdev.inl_injective (C : CommonSubdev D₁ D₂) : Function.Injective C.inl := by
  intro x x' h; exact Quotient.exact h

theorem CommonSubdev.inr_injective (C : CommonSubdev D₁ D₂) : Function.Injective C.inr := by
  intro y y' h; exact Quotient.exact h

theorem CommonSubdev.inl_eq_inr_iff (C : CommonSubdev D₁ D₂) (x : D₁.M) (y : D₂.M) :
    C.inl x = C.inr y ↔ x ∈ C.map.source ∧ C.map x = y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem CommonSubdev.range_inl_union_range_inr (C : CommonSubdev D₁ D₂) :
    range C.inl ∪ range C.inr = univ := by
  ext p
  simp only [mem_union, mem_range, mem_univ, iff_true]
  refine Quotient.inductionOn p fun z => ?_
  cases z with
  | inl x => exact Or.inl ⟨x, rfl⟩
  | inr y => exact Or.inr ⟨y, rfl⟩

theorem CommonSubdev.inl_isOpenEmbedding (C : CommonSubdev D₁ D₂) :
    Topology.IsOpenEmbedding C.inl := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp continuous_inl) C.inl_injective fun U hU => ?_
  change IsOpen (Quotient.mk (glueSetoid C) ⁻¹' (C.inl '' U))
  rw [isOpen_sum_iff]
  constructor
  · convert hU using 1
    ext x; exact ⟨fun ⟨a, ha, h⟩ => C.inl_injective h ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩
  · have heq : Sum.inr ⁻¹' (Quotient.mk (glueSetoid C) ⁻¹' (C.inl '' U)) =
        C.map.target ∩ C.map.symm ⁻¹' (U ∩ C.map.source) := by
      ext y; simp only [mem_preimage, mem_inter_iff]
      constructor
      · rintro ⟨x, hxU, hxy⟩
        obtain ⟨hxs, hmy⟩ := (C.inl_eq_inr_iff x y).1 hxy
        refine ⟨hmy ▸ C.map.map_source hxs, ?_, ?_⟩
        · rw [← hmy, C.map.left_inv hxs]; exact hxU
        · rw [← hmy, C.map.left_inv hxs]; exact hxs
      · rintro ⟨hyt, hxU, hxs⟩
        refine ⟨C.map.symm y, hxU, (C.inl_eq_inr_iff _ _).2 ⟨hxs, C.map.right_inv hyt⟩⟩
    rw [heq]
    exact C.map.continuousOn_invFun.isOpen_inter_preimage C.map.open_target (hU.inter C.map.open_source)

theorem CommonSubdev.inr_isOpenEmbedding (C : CommonSubdev D₁ D₂) :
    Topology.IsOpenEmbedding C.inr := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp continuous_inr) C.inr_injective fun U hU => ?_
  change IsOpen (Quotient.mk (glueSetoid C) ⁻¹' (C.inr '' U))
  rw [isOpen_sum_iff]
  constructor
  · have heq : Sum.inl ⁻¹' (Quotient.mk (glueSetoid C) ⁻¹' (C.inr '' U)) =
        C.map.source ∩ C.map ⁻¹' (U ∩ C.map.target) := by
      ext x; simp only [mem_preimage, mem_inter_iff]
      constructor
      · rintro ⟨y, hyU, hxy⟩
        obtain ⟨hxs, hmy⟩ := (C.inl_eq_inr_iff x y).1 hxy.symm
        exact ⟨hxs, hmy.symm ▸ hyU, hmy.symm ▸ C.map.map_source hxs⟩
      · rintro ⟨hxs, hyU, _⟩
        exact ⟨C.map x, hyU, ((C.inl_eq_inr_iff _ _).2 ⟨hxs, rfl⟩).symm⟩
    rw [heq]
    exact C.map.continuousOn_toFun.isOpen_inter_preimage C.map.open_source (hU.inter C.map.open_target)
  · convert hU using 1
    ext y; exact ⟨fun ⟨a, ha, h⟩ => C.inr_injective h ▸ ha, fun hy => ⟨y, hy, rfl⟩⟩

theorem CommonSubdev.secondCountable [Nonempty S] (C : CommonSubdev D₁ D₂) :
    SecondCountableTopology (GluedSpace C) := by
  let _ : SecondCountableTopology D₁.M := D₁.secondCountable
  let _ : SecondCountableTopology D₂.M := D₂.secondCountable
  obtain ⟨B₁, hB₁_ct, _, hB₁⟩ := TopologicalSpace.exists_countable_basis D₁.M
  obtain ⟨B₂, hB₂_ct, _, hB₂⟩ := TopologicalSpace.exists_countable_basis D₂.M
  refine ⟨⟨(Set.image C.inl '' B₁) ∪ (Set.image C.inr '' B₂),
    (hB₁_ct.image _).union (hB₂_ct.image _), ?_⟩⟩
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom
  · rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩)
    · exact C.inl_isOpenEmbedding.isOpenMap U (hB₁.isOpen hU)
    · exact C.inr_isOpenEmbedding.isOpenMap U (hB₂.isOpen hU)
  · intro p W hpW oW
    have hp_cov := C.range_inl_union_range_inr.symm ▸ mem_univ p
    rcases hp_cov with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨U, hUB, hxU, hUW⟩ := hB₁.mem_nhds_iff.1
        ((oW.preimage C.inl_isOpenEmbedding.continuous).mem_nhds hpW)
      exact ⟨C.inl '' U, Or.inl ⟨U, hUB, rfl⟩, ⟨x, hxU, rfl⟩, image_subset_iff.2 hUW⟩
    · obtain ⟨U, hUB, hyU, hUW⟩ := hB₂.mem_nhds_iff.1
        ((oW.preimage C.inr_isOpenEmbedding.continuous).mem_nhds hpW)
      exact ⟨C.inr '' U, Or.inr ⟨U, hUB, rfl⟩, ⟨y, hyU, rfl⟩, image_subset_iff.2 hUW⟩

theorem CommonSubdev.connected [Nonempty S] (C : CommonSubdev D₁ D₂) :
    ConnectedSpace (GluedSpace C) := by
  let s₀ : S := Classical.choice ‹Nonempty S›
  have h1 : IsPreconnected (range C.inl) := isPreconnected_range C.inl_isOpenEmbedding.continuous
  have h2 : IsPreconnected (range C.inr) := isPreconnected_range C.inr_isOpenEmbedding.continuous
  have hne : (range C.inl ∩ range C.inr).Nonempty :=
    ⟨C.inl (D₁.marking.map s₀), mem_range_self _,
      ⟨D₂.marking.map s₀, ((C.inl_eq_inr_iff _ _).2
        ⟨C.marking_sub (mem_range_self s₀), C.fixes_marking s₀⟩).symm⟩⟩
  refine { toNonempty := ⟨C.inl (D₁.marking.map s₀)⟩, isPreconnected_univ := ?_ }
  rw [← C.range_inl_union_range_inr]
  exact h1.union' hne h2

/-- Charted space structure on `GluedSpace C` induced from `D₁.M` and `D₂.M`. -/
@[instance_reducible] def CommonSubdev.chartedSpace [Nonempty S] (C : CommonSubdev D₁ D₂) :
    ChartedSpace V (GluedSpace C) := by
  classical
  haveI : Nonempty D₁.M := D₁.nonempty
  haveI : Nonempty D₂.M := D₂.nonempty
  let e₁ := C.inl_isOpenEmbedding.toOpenPartialHomeomorph C.inl
  let e₂ := C.inr_isOpenEmbedding.toOpenPartialHomeomorph C.inr
  let mkChart (p : GluedSpace C) : OpenPartialHomeomorph (GluedSpace C) V :=
    if h : p ∈ range C.inl then
      e₁.symm.trans (chartAt V (e₁.symm p))
    else
      e₂.symm.trans (chartAt V (e₂.symm p))
  refine {
    atlas := range mkChart
    chartAt := mkChart
    mem_chart_source := fun p => by
      dsimp only [mkChart]
      split_ifs with h
      · exact ⟨by simpa [e₁, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] using h,
          mem_chart_source V (e₁.symm p)⟩
      · have h2 : p ∈ range C.inr := (C.range_inl_union_range_inr.symm ▸ mem_univ p).resolve_left h
        exact ⟨by simpa [e₂, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] using h2,
          mem_chart_source V (e₂.symm p)⟩
    chart_mem_atlas := fun p => mem_range_self p
  }

/-- Smooth manifold structure on `GluedSpace C`. -/
theorem CommonSubdev.isManifold [Nonempty S] (C : CommonSubdev D₁ D₂) :
    letI : ChartedSpace V (GluedSpace C) := C.chartedSpace
    IsManifold 𝓘(ℝ, V) ∞ (GluedSpace C) := by
  let _ : ChartedSpace V (GluedSpace C) := C.chartedSpace
  have : Nonempty D₁.M := D₁.nonempty
  have : Nonempty D₂.M := D₂.nonempty
  let e₁ := C.inl_isOpenEmbedding.toOpenPartialHomeomorph C.inl
  let e₂ := C.inr_isOpenEmbedding.toOpenPartialHomeomorph C.inr
  refine { compatible := fun hc hc' => ?_ }
  obtain ⟨p, rfl⟩ := hc
  obtain ⟨q, rfl⟩ := hc'
  have hcont_11 (x y : D₁.M) :
      ((e₁.symm.trans (chartAt V x)).symm.trans (e₁.symm.trans (chartAt V y))) =
      ((chartAt V x).symm.trans (chartAt V y)) := by
    refine OpenPartialHomeomorph.ext _ _ (fun v => ?_) (fun v => ?_) ?_
    · change chartAt V y (e₁.symm (e₁ ((chartAt V x).symm v))) = chartAt V y ((chartAt V x).symm v)
      rw [e₁.left_inv (by simp [e₁])]
    · change chartAt V x (e₁.symm (e₁ ((chartAt V y).symm v))) = chartAt V x ((chartAt V y).symm v)
      rw [e₁.left_inv (by simp [e₁])]
    · ext v
      have hsrc : ∀ z : D₁.M, e₁ z ∈ e₁.target := fun z => e₁.map_source (by simp [e₁])
      have hlinv : ∀ z : D₁.M, e₁.symm (e₁ z) = z := fun z => e₁.left_inv (by simp [e₁])
      change (v ∈ (chartAt V x).target ∧ (chartAt V x).symm v ∈ e₁.source) ∧
          (e₁ ((chartAt V x).symm v) ∈ e₁.target ∧ e₁.symm (e₁ ((chartAt V x).symm v)) ∈ (chartAt V y).source) ↔
        v ∈ (chartAt V x).target ∧ (chartAt V x).symm v ∈ (chartAt V y).source
      simp only [hsrc, hlinv, show e₁.source = univ from Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ C.inl_isOpenEmbedding,
        mem_univ, and_true, true_and]
  have hcont_22 (x y : D₂.M) :
      ((e₂.symm.trans (chartAt V x)).symm.trans (e₂.symm.trans (chartAt V y))) =
      ((chartAt V x).symm.trans (chartAt V y)) := by
    refine OpenPartialHomeomorph.ext _ _ (fun v => ?_) (fun v => ?_) ?_
    · change chartAt V y (e₂.symm (e₂ ((chartAt V x).symm v))) = chartAt V y ((chartAt V x).symm v)
      rw [e₂.left_inv (by simp [e₂])]
    · change chartAt V x (e₂.symm (e₂ ((chartAt V y).symm v))) = chartAt V x ((chartAt V y).symm v)
      rw [e₂.left_inv (by simp [e₂])]
    · ext v
      have hsrc : ∀ z : D₂.M, e₂ z ∈ e₂.target := fun z => e₂.map_source (by simp [e₂])
      have hlinv : ∀ z : D₂.M, e₂.symm (e₂ z) = z := fun z => e₂.left_inv (by simp [e₂])
      change (v ∈ (chartAt V x).target ∧ (chartAt V x).symm v ∈ e₂.source) ∧
          (e₂ ((chartAt V x).symm v) ∈ e₂.target ∧ e₂.symm (e₂ ((chartAt V x).symm v)) ∈ (chartAt V y).source) ↔
        v ∈ (chartAt V x).target ∧ (chartAt V x).symm v ∈ (chartAt V y).source
      simp only [hsrc, hlinv, show e₂.source = univ from Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ C.inr_isOpenEmbedding,
        mem_univ, and_true, true_and]
  have hmem_12 (x : D₁.M) (y : D₂.M) :
      (e₁.symm.trans (chartAt V x)).symm.trans (e₂.symm.trans (chartAt V y)) ∈ contDiffGroupoid ∞ 𝓘(ℝ, V) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    have hfw : ContDiffOn ℝ ∞ (((e₁.symm.trans (chartAt V x)).symm.trans (e₂.symm.trans (chartAt V y))) : V → V)
        ((e₁.symm.trans (chartAt V x)).symm.trans (e₂.symm.trans (chartAt V y))).source := by
      intro v hv
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
        mem_inter_iff, mem_preimage] at hv
      have hsrc : (chartAt V x).symm v ∈ C.map.source := by
        obtain ⟨y', hy'⟩ := hv.2.1
        have heq : C.inl ((chartAt V x).symm v) = C.inr y' := by
          simpa [e₁, eq_comm, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply] using hy'
        exact ((C.inl_eq_inr_iff _ _).1 heq).1
      have hev : (((e₁.symm.trans (chartAt V x)).symm.trans (e₂.symm.trans (chartAt V y))) : V → V) =ᶠ[𝓝 v]
          (chartAt V y ∘ C.map ∘ (chartAt V x).symm) := by
        let O : Set V := ((chartAt V x).target ∩ (chartAt V x).symm ⁻¹' C.map.source) ∩
          (chartAt V x).symm ⁻¹' (C.map ⁻¹' (chartAt V y).source)
        have oO : IsOpen O := by
          have o1 : IsOpen ((chartAt V x).target ∩ (chartAt V x).symm ⁻¹' C.map.source) :=
            (chartAt V x).continuousOn_invFun.isOpen_inter_preimage (chartAt V x).open_target C.map.open_source
          exact (C.map.continuousOn_toFun.comp ((chartAt V x).continuousOn_invFun.mono inter_subset_left)
            (fun _ h => h.2)).isOpen_inter_preimage o1 (chartAt V y).open_source
        have hvO : v ∈ O := ⟨⟨hv.1.1, hsrc⟩, by
          have hcy : e₂.symm (e₁ ((chartAt V x).symm v)) = C.map ((chartAt V x).symm v) := by
            apply C.inr_injective
            rw [show C.inr (e₂.symm (e₁ ((chartAt V x).symm v))) = e₂ (e₂.symm (e₁ ((chartAt V x).symm v))) from rfl,
                e₂.right_inv (show e₁ ((chartAt V x).symm v) ∈ e₂.target from hv.2.1)]
            exact (C.inl_eq_inr_iff _ _).2 ⟨hsrc, rfl⟩
          change C.map ((chartAt V x).symm v) ∈ (chartAt V y).source
          rw [← hcy]; exact hv.2.2⟩
        refine Filter.mem_of_superset (oO.mem_nhds hvO) fun w hw => ?_
        change chartAt V y (e₂.symm (e₁ ((chartAt V x).symm w))) = chartAt V y (C.map ((chartAt V x).symm w))
        congr 1; apply C.inr_injective
        have hin2 : e₁ ((chartAt V x).symm w) ∈ e₂.target := by
          rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
          exact ⟨C.map ((chartAt V x).symm w), ((C.inl_eq_inr_iff _ _).2 ⟨hw.1.2, rfl⟩).symm⟩
        rw [show C.inr (e₂.symm (e₁ ((chartAt V x).symm w))) = e₂ (e₂.symm (e₁ ((chartAt V x).symm w))) from rfl,
            e₂.right_inv hin2]
        exact (C.inl_eq_inr_iff _ _).2 ⟨hw.1.2, rfl⟩
      have hcx := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, V)) (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) x) hv.1.1
      have hcm := C.isometry.1.contMDiffAt (C.map.open_source.mem_nhds hsrc)
      have hcy_mem : C.map ((chartAt V x).symm v) ∈ (chartAt V y).source := by
        have hcy : e₂.symm (e₁ ((chartAt V x).symm v)) = C.map ((chartAt V x).symm v) := by
          apply C.inr_injective
          rw [show C.inr (e₂.symm (e₁ ((chartAt V x).symm v))) = e₂ (e₂.symm (e₁ ((chartAt V x).symm v))) from rfl,
              e₂.right_inv (show e₁ ((chartAt V x).symm v) ∈ e₂.target from hv.2.1)]
          exact (C.inl_eq_inr_iff _ _).2 ⟨hsrc, rfl⟩
        rw [← hcy]; exact hv.2.2
      have hcy := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, V)) (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) y) hcy_mem
      have hsm := ((hcy.comp ((chartAt V x).symm v) hcm).comp v hcx).contDiffAt.congr_of_eventuallyEq hev
      exact hsm.contDiffWithinAt
    have hbw : ContDiffOn ℝ ∞ (((e₁.symm.trans (chartAt V x)).symm.trans (e₂.symm.trans (chartAt V y))).symm : V → V)
        ((e₁.symm.trans (chartAt V x)).symm.trans (e₂.symm.trans (chartAt V y))).target := by
      intro w hw
      simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
        OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        mem_inter_iff, mem_preimage] at hw
      have htgt : (chartAt V y).symm w ∈ C.map.target := by
        obtain ⟨x', hx'⟩ := hw.2.1
        have heq : C.inl x' = C.inr ((chartAt V y).symm w) := by
          simpa [e₂, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply] using hx'
        obtain ⟨hxs, hmy⟩ := (C.inl_eq_inr_iff _ _).1 heq
        exact hmy ▸ C.map.map_source hxs
      have hev : (((e₁.symm.trans (chartAt V x)).symm.trans (e₂.symm.trans (chartAt V y))).symm : V → V) =ᶠ[𝓝 w]
          (chartAt V x ∘ C.map.symm ∘ (chartAt V y).symm) := by
        let O : Set V := ((chartAt V y).target ∩ (chartAt V y).symm ⁻¹' C.map.target) ∩
          (chartAt V y).symm ⁻¹' (C.map.symm ⁻¹' (chartAt V x).source)
        have oO : IsOpen O := by
          have o1 : IsOpen ((chartAt V y).target ∩ (chartAt V y).symm ⁻¹' C.map.target) :=
            (chartAt V y).continuousOn_invFun.isOpen_inter_preimage (chartAt V y).open_target C.map.open_target
          exact (C.map.continuousOn_invFun.comp ((chartAt V y).continuousOn_invFun.mono inter_subset_left)
            (fun _ h => h.2)).isOpen_inter_preimage o1 (chartAt V x).open_source
        have hwO : w ∈ O := ⟨⟨hw.1.1, htgt⟩, by
          have hcx : e₁.symm (e₂ ((chartAt V y).symm w)) = C.map.symm ((chartAt V y).symm w) := by
            apply C.inl_injective
            rw [show C.inl (e₁.symm (e₂ ((chartAt V y).symm w))) = e₁ (e₁.symm (e₂ ((chartAt V y).symm w))) from rfl,
                e₁.right_inv (show e₂ ((chartAt V y).symm w) ∈ e₁.target from hw.2.1)]
            exact ((C.inl_eq_inr_iff _ _).2 ⟨C.map.map_target htgt, C.map.right_inv htgt⟩).symm
          change C.map.symm ((chartAt V y).symm w) ∈ (chartAt V x).source
          rw [← hcx]; exact hw.2.2⟩
        refine Filter.mem_of_superset (oO.mem_nhds hwO) fun u hu => ?_
        change chartAt V x (e₁.symm (e₂ ((chartAt V y).symm u))) = chartAt V x (C.map.symm ((chartAt V y).symm u))
        congr 1; apply C.inl_injective
        have hin1 : e₂ ((chartAt V y).symm u) ∈ e₁.target := by
          rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
          exact ⟨C.map.symm ((chartAt V y).symm u), (C.inl_eq_inr_iff _ _).2 ⟨C.map.map_target hu.1.2, C.map.right_inv hu.1.2⟩⟩
        rw [show C.inl (e₁.symm (e₂ ((chartAt V y).symm u))) = e₁ (e₁.symm (e₂ ((chartAt V y).symm u))) from rfl,
            e₁.right_inv hin1]
        exact ((C.inl_eq_inr_iff _ _).2 ⟨C.map.map_target hu.1.2, C.map.right_inv hu.1.2⟩).symm
      have hcy := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, V)) (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) y) hw.1.1
      have hcm := C.isometry.2.1.contMDiffAt (C.map.open_target.mem_nhds htgt)
      have hcx_mem : C.map.symm ((chartAt V y).symm w) ∈ (chartAt V x).source := by
        have hcx : e₁.symm (e₂ ((chartAt V y).symm w)) = C.map.symm ((chartAt V y).symm w) := by
          apply C.inl_injective
          rw [show C.inl (e₁.symm (e₂ ((chartAt V y).symm w))) = e₁ (e₁.symm (e₂ ((chartAt V y).symm w))) from rfl,
              e₁.right_inv (show e₂ ((chartAt V y).symm w) ∈ e₁.target from hw.2.1)]
          exact ((C.inl_eq_inr_iff _ _).2 ⟨C.map.map_target htgt, C.map.right_inv htgt⟩).symm
        rw [← hcx]; exact hw.2.2
      have hcx := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, V)) (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) x) hcx_mem
      have hsm := ((hcx.comp ((chartAt V y).symm w) hcm).comp w hcy).contDiffAt.congr_of_eventuallyEq hev
      exact hsm.contDiffWithinAt
    exact ⟨by simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, preimage_id, range_id, inter_univ] using hfw,
           by simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, preimage_id, range_id, inter_univ] using hbw⟩
  dsimp only [CommonSubdev.chartedSpace]
  split_ifs with hp hq
  · rw [hcont_11]; exact StructureGroupoid.compatible_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
  · exact hmem_12 _ _
  · exact (contDiffGroupoid ∞ 𝓘(ℝ, V)).symm (hmem_12 _ _)
  · rw [hcont_22]; exact StructureGroupoid.compatible_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)

end GlueQuotient

section TransportMarking

variable {X : Type uX} {S : Type uS}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S]
  {a : VacuumInitialData X S}
  {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]

omit [CompleteSpace X] [FiniteDimensional ℝ X] [IsManifold 𝓘(ℝ, X) ∞ S] [CompleteSpace V] [FiniteDimensional ℝ V] in
/-- Post-composing a smooth embedding with a smooth open embedding yields a smooth embedding. -/
theorem isSmoothEmbedding_comp_open
    {M N : Type*}
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ, V) ∞ N]
    {f : S → M} (hf : Manifold.IsSmoothEmbedding 𝓘(ℝ, X) 𝓘(ℝ, V) ∞ f)
    {e : OpenPartialHomeomorph M N} (hopen : Topology.IsOpenEmbedding (e : M → N))
    (hsrc : e.source = univ)
    (hsm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (e : M → N) e.source)
    (hsm_inv : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (e.symm : N → M) e.target) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, X) 𝓘(ℝ, V) ∞ ((e : M → N) ∘ f) := by
  refine ⟨?_, hopen.isEmbedding.comp hf.isEmbedding⟩
  have hF := hf.isImmersion.isImmersionOfComplement_complement
  apply Manifold.IsImmersionOfComplement.isImmersion (F := hf.isImmersion.complement)
  intro s
  have hs := hF s
  have he_cont : Continuous (e : M → N) := hopen.continuous
  have hcod_mem : e.symm.trans hs.codChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ N := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · intro q hq
      have hq1 : q ∈ e.target := hq.1
      have hq2 : e.symm q ∈ hs.codChart.source := hq.2
      exact (contMDiffAt_of_mem_maximalAtlas hs.codChart_mem_maximalAtlas hq2).comp q
        (hsm_inv.contMDiffAt (e.open_target.mem_nhds hq1)) |>.contMDiffWithinAt
    · intro v hv
      have hv1 : v ∈ hs.codChart.target := hv.1
      have hv2 : hs.codChart.symm v ∈ e.source := hsrc ▸ mem_univ _
      exact (hsm.contMDiffAt (e.open_source.mem_nhds hv2)).comp v
        (contMDiffAt_symm_of_mem_maximalAtlas hs.codChart_mem_maximalAtlas hv1) |>.contMDiffWithinAt
  have hfs_in : e (f s) ∈ (e.symm.trans hs.codChart).source := by
    refine ⟨e.map_source (hsrc ▸ mem_univ _), ?_⟩
    simp only [mem_preimage, OpenPartialHomeomorph.symm_symm]
    rw [e.left_inv (hsrc ▸ mem_univ _)]
    exact hs.mem_codChart_source
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (he_cont.continuousAt.comp hs.continuousAt) hs.equiv hs.domChart (e.symm.trans hs.codChart)
    hs.mem_domChart_source hfs_in hs.domChart_mem_maximalAtlas hcod_mem ?_
  intro u hu
  have heq_ext : ((e.symm.trans hs.codChart).extend 𝓘(ℝ, V)) ((e : M → N) (f ((hs.domChart.extend 𝓘(ℝ, X)).symm u))) =
      (hs.codChart.extend 𝓘(ℝ, V)) (f ((hs.domChart.extend 𝓘(ℝ, X)).symm u)) := by
    change hs.codChart (e.symm (e (f ((hs.domChart.extend 𝓘(ℝ, X)).symm u)))) =
      hs.codChart (f ((hs.domChart.extend 𝓘(ℝ, X)).symm u))
    rw [e.left_inv (hsrc ▸ mem_univ _)]
  exact heq_ext.trans (hs.writtenInCharts hu)

/-- Push a `GHDevelopment`'s marked spacelike hypersurface, unit future normal,
and initial data conditions forward along an orientation-preserving open
isometric embedding into a smooth Lorentzian manifold `M₀`. -/
def transportMarking
    {M₀ : Type uM} [TopologicalSpace M₀] [ChartedSpace V M₀] [IsManifold 𝓘(ℝ, V) ∞ M₀]
    {G₀ : LorentzianMetric 𝓘(ℝ, V) M₀} {T₀ : TimeOrientation G₀}
    (D : GHDevelopment.{uM, uX, uS, uV} a V)
    {emb : D.M → M₀} (hopen : Topology.IsOpenEmbedding emb)
    (hiso : D.metric.IsLocalIsometry G₀ (hopen.toOpenPartialHomeomorph emb))
    (hori : D.orient.Preserves T₀ (hopen.toOpenPartialHomeomorph emb)) :
    { m₀ : SpacelikeMarking G₀ X S //
        m₀.map = emb ∘ D.marking.map ∧
        (∀ s : S, m₀.normal s =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) emb (D.marking.map s) (D.marking.normal s)) ∧
        (∀ s : S, G₀.form (m₀.map s) (T₀.field (m₀.map s)) (m₀.normal s) < 0) ∧
        (∀ (s : S) (u v : TangentSpace 𝓘(ℝ, X) s),
          G₀.sliceFlat 𝓘(ℝ, X) m₀.map s u v = a.metric.form s u v) ∧
        m₀.HasSecondForm a.second } := by
  let e : OpenPartialHomeomorph D.M M₀ := hopen.toOpenPartialHomeomorph emb
  have he_src : e.source = univ := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ hopen
  have he_coe : (e : D.M → M₀) = emb := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ hopen
  have hsm_e : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ emb := fun x => by
    rw [← he_coe]; exact hiso.1.contMDiffAt (e.open_source.mem_nhds (he_src ▸ mem_univ x))
  have hmd_e (x : D.M) : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) emb x :=
    (hsm_e x).mdifferentiableAt (by simp)
  have hmd_m (s : S) : MDifferentiableAt 𝓘(ℝ, X) 𝓘(ℝ, V) D.marking.map s :=
    D.marking.embedded.contMDiff.mdifferentiableAt (x := s) (by simp)
  have hpair (x : D.M) (v w : TangentSpace 𝓘(ℝ, V) x) :
      G₀.form (emb x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) emb x v) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) emb x w) =
        D.metric.form x v w := by
    have h := hiso.2.2 x (he_src ▸ mem_univ x) v w
    rwa [he_coe] at h
  let m₀ : SpacelikeMarking G₀ X S :=
    { map := emb ∘ D.marking.map
      embedded := by
        have h := isSmoothEmbedding_comp_open (e := e) D.marking.embedded hopen he_src hiso.1 hiso.2.1
        rwa [he_coe] at h
      normal := fun s => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) emb (D.marking.map s) (D.marking.normal s)
      smoothNormal := by
        have h := (hsm_e.contMDiff_tangentMap (by simp)).comp D.marking.smoothNormal
        exact h
      unit := fun s => (hpair (D.marking.map s) _ _).trans (D.marking.unit s)
      orth := fun s v => by
        change G₀.form (emb (D.marking.map s))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) emb (D.marking.map s) (D.marking.normal s))
          (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) (emb ∘ D.marking.map) s v) = 0
        rw [mfderiv_comp_apply s (hmd_e _) (hmd_m s) v, hpair]
        exact D.marking.orth s v
      spacelike := fun s v hv => by
        change 0 < G₀.form (emb (D.marking.map s))
          (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) (emb ∘ D.marking.map) s v)
          (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) (emb ∘ D.marking.map) s v)
        rw [mfderiv_comp_apply s (hmd_e _) (hmd_m s) v, hpair]
        exact D.marking.spacelike s v hv }
  have hfut₀ : ∀ s : S, G₀.form (m₀.map s) (T₀.field (m₀.map s)) (m₀.normal s) < 0 := fun s => by
    have hp := hori (D.marking.map s) (he_src ▸ mem_univ _)
    rw [he_coe] at hp
    have hft : T₀.FutureTimelikeAt (m₀.map s) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) emb (D.marking.map s) (D.orient.field (D.marking.map s))) :=
      ⟨by change G₀.form (emb (D.marking.map s)) _ _ < 0; rw [hpair]; exact D.orient.timelike (D.marking.map s), hp⟩
    have hn_ori : G₀.form (m₀.map s) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) emb (D.marking.map s) (D.orient.field (D.marking.map s))) (m₀.normal s) < 0 := by
      change G₀.form (emb (D.marking.map s)) _ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) emb (D.marking.map s) (D.marking.normal s)) < 0
      rw [hpair]; exact D.future_normal s
    have hpos_t := T₀.timelike (m₀.map s)
    have hcontra : ¬ (0 ≤ G₀.form (m₀.map s) (T₀.field (m₀.map s)) (m₀.normal s)) := fun hge => by
      have hneg_lt : G₀.form (m₀.map s) (T₀.field (m₀.map s)) (-m₀.normal s) < 0 := by
        rw [map_neg]
        rcases lt_or_eq_of_le hge with hpos | heq0
        · linarith
        · have hneg_le : G₀.form (m₀.map s) (T₀.field (m₀.map s)) (-m₀.normal s) ≤ 0 := by simp [heq0]
          have hfp := G₀.future_pair_nonpos hpos_t
            ⟨by simp [m₀.unit s], hneg_le⟩
            ⟨hft.1.le, hft.2.le⟩
          rw [map_neg, neg_apply, G₀.symmetric (m₀.map s) (m₀.normal s)] at hfp
          linarith
      have hmix := G₀.future_pair_nonpos hpos_t
        ⟨by simp [m₀.unit s], hneg_lt.le⟩
        ⟨hft.1.le, hft.2.le⟩
      rw [map_neg, neg_apply, G₀.symmetric (m₀.map s) (m₀.normal s)] at hmix
      linarith
    exact lt_of_not_ge hcontra
  have hfirst₀ : ∀ (s : S) (u v : TangentSpace 𝓘(ℝ, X) s),
      G₀.sliceFlat 𝓘(ℝ, X) m₀.map s u v = a.metric.form s u v := fun s u v => by
    change G₀.form (emb (D.marking.map s))
      (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) (emb ∘ D.marking.map) s u)
      (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) (emb ∘ D.marking.map) s v) = a.metric.form s u v
    rw [mfderiv_comp_apply s (hmd_e _) (hmd_m s) u, mfderiv_comp_apply s (hmd_e _) (hmd_m s) v, hpair]
    exact D.first_form s u v
  have hsecond₀ : m₀.HasSecondForm a.second := by
    intro D₀' hG₀' ht₀' s u W Y hW hY yEq
    obtain ⟨DM, hGM, htM⟩ := AtlasConnection.existsCompatibleTorsionFree D.metric.toPseudoRiemannianMetric
    have hsm_inv : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (e.symm : M₀ → D.M) e.target := hiso.2.1
    let Y' : PseudoRiemannianMetric.TangentField 𝓘(ℝ, V) D.M := pushField e.symm Y
    have hY'_md : MDifferentiableAt 𝓘(ℝ, V) (𝓘(ℝ, V)).tangent (fun x : D.M => TotalSpace.mk' V x (Y' x)) (D.marking.map s) := by
      have hm : emb (D.marking.map s) ∈ e.symm.source := by
        rw [OpenPartialHomeomorph.symm_source, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact mem_range_self _
      have h := pushField_mdiffAt hiso.inverse hm (hY.mdifferentiableAt (by simp))
      rwa [show e.symm (emb (D.marking.map s)) = D.marking.map s by
        rw [← he_coe]; exact e.left_inv (he_src ▸ mem_univ _)] at h
    have hY'_sm : ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V)).tangent ∞ (T% Y') (D.marking.map s) := by
      have hmem_t : emb (D.marking.map s) ∈ e.target := by
        rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact mem_range_self _
      have hY_c : ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V)).tangent ∞
          ((fun y : M₀ => TotalSpace.mk' V y (Y y)) ∘ emb) (D.marking.map s) :=
        hY.comp (D.marking.map s) (hsm_e (D.marking.map s))
      have htm_inv : ContMDiffAt (𝓘(ℝ, V)).tangent (𝓘(ℝ, V)).tangent ∞
          (tangentMap 𝓘(ℝ, V) 𝓘(ℝ, V) (e.symm : M₀ → D.M))
          (TotalSpace.mk' V (emb (D.marking.map s)) (Y (emb (D.marking.map s)))) :=
        (hsm_inv.contMDiffAt (e.open_target.mem_nhds hmem_t)).contMDiffAt_tangentMap (by simp)
      have hcomp_sm := htm_inv.comp (D.marking.map s) hY_c
      refine hcomp_sm.congr_of_eventuallyEq ?_
      filter_upwards [Filter.univ_mem] with x _
      have hx_src : x ∈ e.source := he_src ▸ mem_univ x
      have hx_eq : e.symm (emb x) = x := by rw [← he_coe]; exact e.left_inv hx_src
      refine TotalSpace.ext hx_eq.symm ?_
      have h1 : e.symm (emb x) = x := hx_eq
      have h2 : e x = emb x := congrFun he_coe x
      have : (e.symm : M₀ → D.M) (e x) = (e.symm : M₀ → D.M) (emb x) := congrArg e.symm h2
      dsimp only [Y', pushField, Function.comp_apply, tangentMap]
      simp only [OpenPartialHomeomorph.symm_symm]
      rw [h2]
      exact HEq.rfl
    have hpre := localIsometry_preserves_connection hiso DM D₀' hGM htM hG₀' ht₀'
      (he_src ▸ mem_univ (D.marking.map s)) Y' hY'_md (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) D.marking.map s u)
    have hpush_eq : pushField e Y' =ᶠ[𝓝 (m₀.map s)] Y := by
      have hopen_t : IsOpen e.target := e.open_target
      have hmem_t : m₀.map s ∈ e.target := by
        rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact ⟨D.marking.map s, rfl⟩
      filter_upwards [hopen_t.mem_nhds hmem_t] with y hy
      unfold pushField
      change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e (e.symm y) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (e (e.symm y)) (Y (e (e.symm y)))) = Y y
      rw [e.right_inv hy]
      have hev : (e : D.M → M₀) ∘ (e.symm : M₀ → D.M) =ᶠ[𝓝 y] _root_.id :=
        Filter.mem_of_superset (hopen_t.mem_nhds hy) fun z hz => e.right_inv hz
      have hch := mfderiv_comp_apply y
        (hiso.1.contMDiffAt (e.open_source.mem_nhds (e.map_target hy)) |>.mdifferentiableAt (by simp))
        (hsm_inv.contMDiffAt (hopen_t.mem_nhds hy) |>.mdifferentiableAt (by simp)) (Y y)
      change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e : D.M → M₀) (e.symm y) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm y (Y y)) = Y y
      rw [← hch, hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)), mfderiv_id]; rfl
    have hpush_md : MDifferentiableAt 𝓘(ℝ, V) (𝓘(ℝ, V)).tangent (T% (pushField e Y')) (m₀.map s) :=
      pushField_mdiffAt hiso (he_src ▸ mem_univ _) hY'_md
    have hDN_eq : D₀' (pushField e Y') (e (D.marking.map s)) = D₀' Y (e (D.marking.map s)) := by
      have hm_eq : e (D.marking.map s) = m₀.map s := congrFun he_coe _
      rw [hm_eq]
      exact D₀'.isCovariantDerivativeOn.congr_of_eventuallyEq hpush_md (hY.mdifferentiableAt (by simp)) Filter.univ_mem hpush_eq
    have hres := D.second_form DM hGM htM s u W Y' hW hY'_sm (yEq.mono fun z hz => by
      have h1 : Y' (D.marking.map z) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (m₀.map z) (Y (m₀.map z)) := by
        have hcoe : (e : D.M → M₀) (D.marking.map z) = m₀.map z := congrFun he_coe _
        dsimp only [Y', pushField]
        simp only [OpenPartialHomeomorph.symm_symm]
        exact congrArg (fun q => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm q (Y q)) hcoe
      rw [h1, hz]
      have hch1 := mfderiv_comp_apply z (hmd_e (D.marking.map z)) (hmd_m z) (W z)
      rw [hch1]
      have hinv_eq : (e.symm : M₀ → D.M) ∘ (e : D.M → M₀) =ᶠ[𝓝 (D.marking.map z)] _root_.id :=
        Filter.mem_of_superset (e.open_source.mem_nhds (he_src ▸ mem_univ _)) fun w hw => e.left_inv hw
      have hch2 := mfderiv_comp_apply (D.marking.map z)
        (hsm_inv.contMDiffAt (e.open_target.mem_nhds (by rw [← he_coe]; exact e.map_source (he_src ▸ mem_univ _))) |>.mdifferentiableAt (by simp))
        (hmd_e (D.marking.map z)) (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) D.marking.map z (W z))
      have hev_m : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (emb (D.marking.map z))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) emb (D.marking.map z) (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) D.marking.map z (W z))) =
          mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) D.marking.map z (W z) := by
        rw [← he_coe] at *
        rw [← hch2, hinv_eq.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)), mfderiv_id]; rfl
      exact hev_m)
    rw [hDN_eq] at hpre
    have hG := congrArg (fun w => G₀.form (m₀.map s) (m₀.normal s) w) hpre
    have hch_u : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e (D.marking.map s) (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) D.marking.map s u) =
        mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) m₀.map s u := by
      rw [he_coe]; exact (mfderiv_comp_apply s (hmd_e _) (hmd_m s) u).symm
    change G₀.form (m₀.map s) (m₀.normal s) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) emb (D.marking.map s) (DM Y' (D.marking.map s) _)) =
      G₀.form (m₀.map s) (m₀.normal s) (D₀' Y (m₀.map s) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e (D.marking.map s) _)) at hG
    rw [hch_u] at hG
    exact hG.symm.trans ((hpair (D.marking.map s) _ _).trans hres)
  exact ⟨m₀, rfl, fun _ => rfl, hfut₀, hfirst₀, hsecond₀⟩

end TransportMarking

section GluedDevelopment

variable {X : Type uX} {S : Type uS}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S] [Nonempty S]
  {a : VacuumInitialData X S}
  {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]
  {D₁ D₂ : GHDevelopment.{uM, uX, uS, uV} a V}

/-- Assuming `GluedSpace C` is Hausdorff, it carries a genuine `GHDevelopment`
structure receiving Cauchy-fixing time-oriented isometric open embeddings from
both `D₁` and `D₂`. -/
def GluedSpace.glued (C : CommonSubdev D₁ D₂)
    [T2Space (GluedSpace C)] :
    { D : GHDevelopment.{uM, uX, uS, uV} a V //
        ∃ (ι₁ : D₁.M → D.M) (ι₂ : D₂.M → D.M),
          IsCauchyFixingEmbedding D₁ D ι₁ ∧ IsCauchyFixingEmbedding D₂ D ι₂ } := by
  classical
  letI : ChartedSpace V (GluedSpace C) := C.chartedSpace
  haveI : IsManifold 𝓘(ℝ, V) ∞ (GluedSpace C) := C.isManifold
  haveI : SecondCountableTopology (GluedSpace C) := C.secondCountable
  haveI : ConnectedSpace (GluedSpace C) := C.connected
  haveI : LocallyCompactSpace (GluedSpace C) := ChartedSpace.locallyCompactSpace V (GluedSpace C)
  haveI : SigmaCompactSpace (GluedSpace C) := inferInstance
  haveI : Nonempty D₁.M := D₁.nonempty
  haveI : Nonempty D₂.M := D₂.nonempty
  let e₁ : OpenPartialHomeomorph D₁.M (GluedSpace C) := C.inl_isOpenEmbedding.toOpenPartialHomeomorph C.inl
  let e₂ : OpenPartialHomeomorph D₂.M (GluedSpace C) := C.inr_isOpenEmbedding.toOpenPartialHomeomorph C.inr
  have he₁_src : e₁.source = univ := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ C.inl_isOpenEmbedding
  have he₂_src : e₂.source = univ := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ C.inr_isOpenEmbedding
  have he₁_tgt : e₁.target = range C.inl := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ C.inl_isOpenEmbedding
  have he₂_tgt : e₂.target = range C.inr := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ C.inr_isOpenEmbedding
  have he₁_coe : (e₁ : D₁.M → GluedSpace C) = C.inl := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ C.inl_isOpenEmbedding
  have he₂_coe : (e₂ : D₂.M → GluedSpace C) = C.inr := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ C.inr_isOpenEmbedding
  -- Smoothness of e₁, e₂ and their inverses
  have hsm₁ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (e₁ : D₁.M → GluedSpace C) e₁.source := by
    intro x _
    have hc_mem : e₁.symm.trans (chartAt V x) ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ (GluedSpace C) := by
      have : chartAt V (C.inl x) = e₁.symm.trans (chartAt V x) := by
        dsimp only [chartAt, CommonSubdev.chartedSpace]
        change (if h : C.inl x ∈ range C.inl then e₁.symm.trans (chartAt V (e₁.symm (C.inl x))) else _) = _
        rw [dite_eq_left (mem_range_self x)]
        have hl : e₁.symm (C.inl x) = x := by rw [← he₁_coe]; exact e₁.left_inv (he₁_src ▸ mem_univ x)
        rw [hl]
      rw [← this]; exact IsManifold.chart_mem_maximalAtlas (C.inl x)
    have hcomp := (contMDiffAt_symm_of_mem_maximalAtlas hc_mem
      (show chartAt V x x ∈ (e₁.symm.trans (chartAt V x)).target from
        ⟨mem_chart_target V x, by simp [he₁_src]⟩)).comp x
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source V x))
    refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(chartAt V x).open_source.mem_nhds (mem_chart_source V x)] with z hz
    change e₁ z = e₁ ((chartAt V x).symm (chartAt V x z))
    rw [(chartAt V x).left_inv hz]
  have hsm₁_inv : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (e₁.symm : GluedSpace C → D₁.M) e₁.target := by
    intro p hp
    rw [he₁_tgt] at hp; obtain ⟨x, rfl⟩ := hp
    have hc_mem : e₁.symm.trans (chartAt V x) ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ (GluedSpace C) := by
      have : chartAt V (C.inl x) = e₁.symm.trans (chartAt V x) := by
        dsimp only [chartAt, CommonSubdev.chartedSpace]
        change (if h : C.inl x ∈ range C.inl then e₁.symm.trans (chartAt V (e₁.symm (C.inl x))) else _) = _
        rw [dite_eq_left (mem_range_self x)]
        have hl : e₁.symm (C.inl x) = x := by rw [← he₁_coe]; exact e₁.left_inv (he₁_src ▸ mem_univ x)
        rw [hl]
      rw [← this]; exact IsManifold.chart_mem_maximalAtlas (C.inl x)
    have hhl : e₁.symm (C.inl x) = x := by rw [← he₁_coe]; exact e₁.left_inv (he₁_src ▸ mem_univ x)
    have hcomp := (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
      (by simp [hhl])).comp (C.inl x)
      (contMDiffAt_of_mem_maximalAtlas hc_mem
        ⟨by simp [he₁_tgt],
         by simp only [mem_preimage, OpenPartialHomeomorph.symm_symm]; rw [hhl]; exact mem_chart_source V x⟩)
    refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(e₁.symm.trans (chartAt V x)).open_source.mem_nhds
      ⟨by simp [he₁_tgt],
       by simp only [mem_preimage, OpenPartialHomeomorph.symm_symm]; rw [hhl]; exact mem_chart_source V x⟩] with q hq
    change e₁.symm q = (chartAt V x).symm (chartAt V x (e₁.symm q))
    have hq2 : e₁.symm q ∈ (chartAt V x).source := by simpa only [mem_preimage, OpenPartialHomeomorph.symm_symm] using hq.2
    rw [(chartAt V x).left_inv hq2]
  have hsm₂ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (e₂ : D₂.M → GluedSpace C) e₂.source := by
    intro z _
    by_cases hz_in : C.inr z ∈ range C.inl
    · obtain ⟨x, hx⟩ := hz_in
      obtain ⟨hxs, hmy⟩ := (C.inl_eq_inr_iff x z).1 hx
      have hcomp := (hsm₁.contMDiffAt (e₁.open_source.mem_nhds (he₁_src ▸ mem_univ x))).comp z
        (C.isometry.2.1.contMDiffAt (C.map.open_target.mem_nhds (hmy ▸ C.map.map_source hxs)))
      refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [C.map.open_target.mem_nhds (hmy ▸ C.map.map_source hxs)] with w hw
      change C.inr w = C.inl (C.map.symm w)
      exact ((C.inl_eq_inr_iff _ _).2 ⟨C.map.map_target hw, C.map.right_inv hw⟩).symm
    · have hc_eq : chartAt V (C.inr z) = e₂.symm.trans (chartAt V z) := by
        dsimp only [chartAt, CommonSubdev.chartedSpace]
        change (if h : C.inr z ∈ range C.inl then _ else e₂.symm.trans (chartAt V (e₂.symm (C.inr z)))) = _
        rw [dite_eq_right hz_in, show e₂.symm (C.inr z) = z by rw [← he₂_coe]; exact e₂.left_inv (he₂_src ▸ mem_univ z)]
      have hhl : e₂.symm (C.inr z) = z := by rw [← he₂_coe]; exact e₂.left_inv (he₂_src ▸ mem_univ z)
      have hcomp := (contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, V)) (hc_eq ▸ IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, V)) (C.inr z))
        (show chartAt V z z ∈ (e₂.symm.trans (chartAt V z)).target from
          ⟨mem_chart_target V z, by simp [he₂_src]⟩)).comp z
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ∞) z) (mem_chart_source V z))
      refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(chartAt V z).open_source.mem_nhds (mem_chart_source V z)] with w hw
      change e₂ w = e₂ ((chartAt V z).symm (chartAt V z w))
      rw [(chartAt V z).left_inv hw]
  have hsm₂_inv : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (e₂.symm : GluedSpace C → D₂.M) e₂.target := by
    intro p hp
    rw [he₂_tgt] at hp; obtain ⟨z, rfl⟩ := hp
    by_cases hz_in : C.inr z ∈ range C.inl
    · obtain ⟨x, hx⟩ := hz_in
      obtain ⟨hxs, hmy⟩ := (C.inl_eq_inr_iff x z).1 hx
      have hhl : e₁.symm (C.inr z) = x := by rw [← hx, ← he₁_coe]; exact e₁.left_inv (he₁_src ▸ mem_univ x)
      have hcomp := (C.isometry.1.contMDiffAt (C.map.open_source.mem_nhds (hhl.symm ▸ hxs))).comp (C.inr z)
        (hsm₁_inv.contMDiffAt (e₁.open_target.mem_nhds (he₁_tgt.symm ▸ (⟨x, hx⟩ : C.inr z ∈ range C.inl))))
      refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
      have hV := ((e₁.symm.continuousOn.isOpen_inter_preimage e₁.open_target C.map.open_source).mem_nhds
        ⟨(show C.inr z ∈ e₁.target by rw [he₁_tgt]; exact ⟨x, hx⟩), by
          change e₁.symm (C.inr z) ∈ C.map.source
          rw [← hx, show e₁.symm (C.inl x) = x by rw [← he₁_coe]; exact e₁.left_inv (he₁_src ▸ mem_univ x)]
          exact hxs⟩)
      filter_upwards [hV] with q hq
      change e₂.symm q = C.map (e₁.symm q)
      apply C.inr_injective
      rw [show C.inr (e₂.symm q) = e₂ (e₂.symm q) by rw [he₂_coe],
          e₂.right_inv (he₂_tgt.symm ▸ (⟨C.map (e₁.symm q), ((C.inl_eq_inr_iff _ _).2 ⟨hq.2, rfl⟩).symm.trans (e₁.right_inv hq.1)⟩ : q ∈ range C.inr))]
      exact (e₁.right_inv hq.1).symm.trans ((C.inl_eq_inr_iff _ _).2 ⟨hq.2, rfl⟩)
    · have hc_eq : chartAt V (C.inr z) = e₂.symm.trans (chartAt V z) := by
        dsimp only [chartAt, CommonSubdev.chartedSpace]
        change (if h : C.inr z ∈ range C.inl then _ else e₂.symm.trans (chartAt V (e₂.symm (C.inr z)))) = _
        rw [dite_eq_right hz_in, show e₂.symm (C.inr z) = z by rw [← he₂_coe]; exact e₂.left_inv (he₂_src ▸ mem_univ z)]
      have hhl : e₂.symm (C.inr z) = z := by rw [← he₂_coe]; exact e₂.left_inv (he₂_src ▸ mem_univ z)
      have hcomp := (contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, V)) (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, V)) z)
        (by simp [hhl])).comp (C.inr z)
        (contMDiffAt_of_mem_maximalAtlas (e := e₂.symm.trans (chartAt V z)) (hc_eq ▸ IsManifold.chart_mem_maximalAtlas (n := ∞) (C.inr z))
          (show C.inr z ∈ (e₂.symm.trans (chartAt V z)).source from
            ⟨by simp [he₂_tgt],
             by simp only [mem_preimage, OpenPartialHomeomorph.symm_symm]; rw [hhl]; exact mem_chart_source V z⟩))
      refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(e₂.symm.trans (chartAt V z)).open_source.mem_nhds
        ⟨by simp [he₂_tgt],
         by simp only [mem_preimage, OpenPartialHomeomorph.symm_symm]; rw [hhl]; exact mem_chart_source V z⟩] with q hq
      change e₂.symm q = (chartAt V z).symm (chartAt V z (e₂.symm q))
      have hq2 : e₂.symm q ∈ (chartAt V z).source := by
        simpa only [mem_preimage, OpenPartialHomeomorph.symm_symm] using hq.2
      rw [(chartAt V z).left_inv hq2]
  -- Pullback metric form
  let Gform1 (p : GluedSpace C) : V →L[ℝ] V →L[ℝ] ℝ :=
    let L : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁.symm p
    let B : V →L[ℝ] V →L[ℝ] ℝ := D₁.metric.form (e₁.symm p)
    ((B.comp L).flip.comp L).flip
  let Gform2 (p : GluedSpace C) : V →L[ℝ] V →L[ℝ] ℝ :=
    let L : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm p
    let B : V →L[ℝ] V →L[ℝ] ℝ := D₂.metric.form (e₂.symm p)
    ((B.comp L).flip.comp L).flip
  let Gform (p : GluedSpace C) : TangentSpace 𝓘(ℝ, V) p →L[ℝ] TangentSpace 𝓘(ℝ, V) p →L[ℝ] ℝ :=
    if p ∈ range C.inl then Gform1 p else Gform2 p
  have hG_on_1 (p : GluedSpace C) (hp : p ∈ range C.inl) (v w : TangentSpace 𝓘(ℝ, V) p) :
      Gform p v w = D₁.metric.form (e₁.symm p)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁.symm p v) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁.symm p w) := by
    have h : Gform p = Gform1 p := by dsimp only [Gform]; exact ite_eq_left hp
    rw [h]; rfl
  have hG_on_2 (p : GluedSpace C) (hp : p ∈ range C.inr) (v w : TangentSpace 𝓘(ℝ, V) p) :
      Gform p v w = D₂.metric.form (e₂.symm p)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm p v) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm p w) := by
    by_cases h1 : p ∈ range C.inl
    · rw [hG_on_1 p h1 v w]
      obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := hp
      have hxy : C.inl x = C.inr y := hx.trans hy.symm
      obtain ⟨hxs, hmy⟩ := (C.inl_eq_inr_iff x y).1 hxy
      have hxe : e₁.symm p = x := by rw [← hx, ← he₁_coe]; exact e₁.left_inv (he₁_src ▸ mem_univ x)
      have hye : e₂.symm p = y := by rw [← hy, ← he₂_coe]; exact e₂.left_inv (he₂_src ▸ mem_univ y)
      have hev : (e₂.symm : GluedSpace C → D₂.M) =ᶠ[𝓝 p] (C.map : D₁.M → D₂.M) ∘ e₁.symm := by
        have hV := (e₁.symm.continuousOn.isOpen_inter_preimage e₁.open_target C.map.open_source).mem_nhds
          ⟨(show p ∈ e₁.target by rw [he₁_tgt]; exact ⟨x, hx⟩), by change e₁.symm p ∈ C.map.source; rwa [hxe]⟩
        filter_upwards [hV] with q hq
        apply C.inr_injective
        rw [show C.inr (e₂.symm q) = e₂ (e₂.symm q) by rw [he₂_coe],
            e₂.right_inv (he₂_tgt.symm ▸ (⟨C.map (e₁.symm q), ((C.inl_eq_inr_iff _ _).2 ⟨hq.2, rfl⟩).symm.trans (e₁.right_inv hq.1)⟩ : q ∈ range C.inr))]
        exact (e₁.right_inv hq.1).symm.trans ((C.inl_eq_inr_iff _ _).2 ⟨hq.2, rfl⟩)
      have hch (u : TangentSpace 𝓘(ℝ, V) p) :
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm p u =
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map : D₁.M → D₂.M) (e₁.symm p) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁.symm p u) := by
        have h1 := congrArg (fun L => L u) (hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)))
        have h2 := mfderiv_comp_apply p
          (C.isometry.1.contMDiffAt (C.map.open_source.mem_nhds (hxe ▸ hxs)) |>.mdifferentiableAt (by simp))
          (hsm₁_inv.contMDiffAt (e₁.open_target.mem_nhds (he₁_tgt.symm ▸ (⟨x, hx⟩ : p ∈ range C.inl))) |>.mdifferentiableAt (by simp)) u
        exact h1.trans h2
      rw [hch v, hch w]
      have hmap_eq : C.map (e₁.symm p) = e₂.symm p := by rw [hxe, hye, hmy]
      rw [← hmap_eq]
      exact (C.isometry.2.2 (e₁.symm p) (hxe ▸ hxs) _ _).symm
    · have h : Gform p = Gform2 p := by dsimp only [Gform]; exact ite_eq_right h1
      rw [h]; rfl
  have hpull_field₁ (c : OpenPartialHomeomorph (GluedSpace C) V)
      (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ (GluedSpace C))
      (u : V) {q : GluedSpace C} (hq : q ∈ c.source) (hq1 : q ∈ range C.inl) :
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁.symm q (AtlasChart.field c u q) =
        AtlasChart.field (e₁.trans c) u (e₁.symm q) := by
    have hc' : e₁.trans c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ D₁.M := by
      apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      · intro z hz; exact (contMDiffAt_of_mem_maximalAtlas hc hz.2).comp z (hsm₁.contMDiffAt (e₁.open_source.mem_nhds hz.1)) |>.contMDiffWithinAt
      · intro v hv; exact (hsm₁_inv.contMDiffAt (e₁.open_target.mem_nhds hv.2)).comp v (contMDiffAt_symm_of_mem_maximalAtlas hc hv.1) |>.contMDiffWithinAt
    have hq' : e₁.symm q ∈ (e₁.trans c).source := ⟨e₁.map_target (he₁_tgt ▸ hq1), by simpa [e₁.right_inv (he₁_tgt ▸ hq1)] using hq⟩
    have hinv_ch := mfderiv_comp_apply q
      (hsm₁.contMDiffAt (e₁.open_source.mem_nhds hq'.1) |>.mdifferentiableAt (by simp))
      (hsm₁_inv.contMDiffAt (e₁.open_target.mem_nhds (he₁_tgt ▸ hq1)) |>.mdifferentiableAt (by simp))
      (AtlasChart.field c u q)
    have hinv_id : (e₁ : D₁.M → GluedSpace C) ∘ (e₁.symm : GluedSpace C → D₁.M) =ᶠ[𝓝 q] _root_.id :=
      Filter.mem_of_superset (e₁.open_target.mem_nhds (he₁_tgt ▸ hq1)) fun z hz => e₁.right_inv hz
    have hpush_c := AtlasChart.push_field c hc u hq
    have hpush_c' := AtlasChart.push_field (e₁.trans c) hc' u hq'
    have hmf_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c q (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ (e₁.symm q) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁.symm q (AtlasChart.field c u q))) = u := by
      have hid : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ (e₁.symm q) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁.symm q (AtlasChart.field c u q)) = AtlasChart.field c u q := by
        rw [← hinv_ch, hinv_id.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)), mfderiv_id]; rfl
      rw [hid]; exact hpush_c
    exact (AtlasChart.deriv_invertible (e₁.trans c) hc' hq').injective (by
      have h1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e₁.trans c) (e₁.symm q) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁.symm q (AtlasChart.field c u q)) = u := by
        have hch2 := mfderiv_comp_apply (e₁.symm q)
          (contMDiffAt_of_mem_maximalAtlas hc (by rwa [e₁.right_inv (he₁_tgt ▸ hq1)]) |>.mdifferentiableAt (by simp))
          (hsm₁.contMDiffAt (e₁.open_source.mem_nhds hq'.1) |>.mdifferentiableAt (by simp))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁.symm q (AtlasChart.field c u q))
        rw [e₁.right_inv (he₁_tgt ▸ hq1)] at hch2
        exact hch2.trans hmf_eq
      exact h1.trans hpush_c'.symm)
  have hpull_field₂ (c : OpenPartialHomeomorph (GluedSpace C) V)
      (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ (GluedSpace C))
      (u : V) {q : GluedSpace C} (hq : q ∈ c.source) (hq2 : q ∈ range C.inr) :
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm q (AtlasChart.field c u q) =
        AtlasChart.field (e₂.trans c) u (e₂.symm q) := by
    have hc' : e₂.trans c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ D₂.M := by
      apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      · intro z hz; exact (contMDiffAt_of_mem_maximalAtlas hc hz.2).comp z (hsm₂.contMDiffAt (e₂.open_source.mem_nhds hz.1)) |>.contMDiffWithinAt
      · intro v hv; exact (hsm₂_inv.contMDiffAt (e₂.open_target.mem_nhds hv.2)).comp v (contMDiffAt_symm_of_mem_maximalAtlas hc hv.1) |>.contMDiffWithinAt
    have hq' : e₂.symm q ∈ (e₂.trans c).source := ⟨e₂.map_target (he₂_tgt ▸ hq2), by simpa [e₂.right_inv (he₂_tgt ▸ hq2)] using hq⟩
    have hinv_ch := mfderiv_comp_apply q
      (hsm₂.contMDiffAt (e₂.open_source.mem_nhds hq'.1) |>.mdifferentiableAt (by simp))
      (hsm₂_inv.contMDiffAt (e₂.open_target.mem_nhds (he₂_tgt ▸ hq2)) |>.mdifferentiableAt (by simp))
      (AtlasChart.field c u q)
    have hinv_id : (e₂ : D₂.M → GluedSpace C) ∘ (e₂.symm : GluedSpace C → D₂.M) =ᶠ[𝓝 q] _root_.id :=
      Filter.mem_of_superset (e₂.open_target.mem_nhds (he₂_tgt ▸ hq2)) fun z hz => e₂.right_inv hz
    have hpush_c := AtlasChart.push_field c hc u hq
    have hpush_c' := AtlasChart.push_field (e₂.trans c) hc' u hq'
    have hmf_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c q (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ (e₂.symm q) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm q (AtlasChart.field c u q))) = u := by
      have hid : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ (e₂.symm q) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm q (AtlasChart.field c u q)) = AtlasChart.field c u q := by
        rw [← hinv_ch, hinv_id.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)), mfderiv_id]; rfl
      rw [hid]; exact hpush_c
    exact (AtlasChart.deriv_invertible (e₂.trans c) hc' hq').injective (by
      have h1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e₂.trans c) (e₂.symm q) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm q (AtlasChart.field c u q)) = u := by
        have hch2 := mfderiv_comp_apply (e₂.symm q)
          (contMDiffAt_of_mem_maximalAtlas hc (by rwa [e₂.right_inv (he₂_tgt ▸ hq2)]) |>.mdifferentiableAt (by simp))
          (hsm₂.contMDiffAt (e₂.open_source.mem_nhds hq'.1) |>.mdifferentiableAt (by simp))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm q (AtlasChart.field c u q))
        rw [e₂.right_inv (he₂_tgt ▸ hq2)] at hch2
        exact hch2.trans hmf_eq
      exact h1.trans hpush_c'.symm)
  -- Helper: mfderiv of e₁.symm / e₂.symm is invertible on target
  have hinv_e₁ (p : GluedSpace C) (hp : p ∈ range C.inl) :
      Function.Bijective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁.symm p) := by
    have hs : e₁.symm p ∈ e₁.source := he₁_src ▸ mem_univ _
    have ht : p ∈ e₁.target := he₁_tgt ▸ hp
    have hL : (e₁.symm : GluedSpace C → D₁.M) ∘ (e₁ : D₁.M → GluedSpace C) =ᶠ[𝓝 (e₁.symm p)] _root_.id :=
      Filter.mem_of_superset (e₁.open_source.mem_nhds hs) fun z hz => e₁.left_inv hz
    have hR : (e₁ : D₁.M → GluedSpace C) ∘ (e₁.symm : GluedSpace C → D₁.M) =ᶠ[𝓝 p] _root_.id :=
      Filter.mem_of_superset (e₁.open_target.mem_nhds ht) fun z hz => e₁.right_inv hz
    have md1 := (hsm₁.contMDiffAt (e₁.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
    have md2 := (hsm₁_inv.contMDiffAt (e₁.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
    constructor
    · intro u v huv
      have h (w : TangentSpace 𝓘(ℝ, V) p) :
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ (e₁.symm p) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁.symm p w) = w := by
        rw [← mfderiv_comp_apply p md1 md2 w, hR.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)), mfderiv_id]; rfl
      rw [← h u, ← h v, huv]
    · intro w
      refine ⟨mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ (e₁.symm p) w, ?_⟩
      have md2' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) e₁.symm (e₁ (e₁.symm p)) := by rw [e₁.right_inv ht]; exact md2
      have h := mfderiv_comp_apply (e₁.symm p) md2' md1 w
      have hcg : ∀ {a b : GluedSpace C} (_ : a = b) (u : TangentSpace 𝓘(ℝ, V) a),
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁.symm a u = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁.symm b u := by
        rintro _ _ rfl _; rfl
      rw [← hcg (e₁.right_inv ht), ← h, hL.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)), mfderiv_id]; rfl
  have hinv_e₂ (p : GluedSpace C) (hp : p ∈ range C.inr) :
      Function.Bijective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm p) := by
    have hs : e₂.symm p ∈ e₂.source := he₂_src ▸ mem_univ _
    have ht : p ∈ e₂.target := he₂_tgt ▸ hp
    have hL : (e₂.symm : GluedSpace C → D₂.M) ∘ (e₂ : D₂.M → GluedSpace C) =ᶠ[𝓝 (e₂.symm p)] _root_.id :=
      Filter.mem_of_superset (e₂.open_source.mem_nhds hs) fun z hz => e₂.left_inv hz
    have hR : (e₂ : D₂.M → GluedSpace C) ∘ (e₂.symm : GluedSpace C → D₂.M) =ᶠ[𝓝 p] _root_.id :=
      Filter.mem_of_superset (e₂.open_target.mem_nhds ht) fun z hz => e₂.right_inv hz
    have md1 := (hsm₂.contMDiffAt (e₂.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
    have md2 := (hsm₂_inv.contMDiffAt (e₂.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
    constructor
    · intro u v huv
      have h (w : TangentSpace 𝓘(ℝ, V) p) :
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ (e₂.symm p) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm p w) = w := by
        rw [← mfderiv_comp_apply p md1 md2 w, hR.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)), mfderiv_id]; rfl
      rw [← h u, ← h v, huv]
    · intro w
      refine ⟨mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ (e₂.symm p) w, ?_⟩
      have md2' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm (e₂ (e₂.symm p)) := by rw [e₂.right_inv ht]; exact md2
      have h := mfderiv_comp_apply (e₂.symm p) md2' md1 w
      have hcg : ∀ {a b : GluedSpace C} (_ : a = b) (u : TangentSpace 𝓘(ℝ, V) a),
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm a u = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm b u := by
        rintro _ _ rfl _; rfl
      rw [← hcg (e₂.right_inv ht), ← h, hL.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)), mfderiv_id]; rfl
  let G : LorentzianMetric 𝓘(ℝ, V) (GluedSpace C) :=
    { form := Gform
      smooth_form := AtlasChart.bilinearSection_smooth_of_fields Gform fun c hc p hp u v => by
        rcases C.range_inl_union_range_inr.symm ▸ mem_univ p with hp1 | hp2
        · have hc' : e₁.trans c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ D₁.M := by
            apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
            · intro z hz; exact (contMDiffAt_of_mem_maximalAtlas hc hz.2).comp z (hsm₁.contMDiffAt (e₁.open_source.mem_nhds hz.1)) |>.contMDiffWithinAt
            · intro w hw; exact (hsm₁_inv.contMDiffAt (e₁.open_target.mem_nhds hw.2)).comp w (contMDiffAt_symm_of_mem_maximalAtlas hc hw.1) |>.contMDiffWithinAt
          have hp' : e₁.symm p ∈ (e₁.trans c).source := ⟨e₁.map_target (he₁_tgt ▸ hp1), by simpa [e₁.right_inv (he₁_tgt ▸ hp1)] using hp⟩
          have hev : (fun q => Gform q (AtlasChart.field c u q) (AtlasChart.field c v q)) =ᶠ[𝓝 p]
              (fun x => D₁.metric.form x (AtlasChart.field (e₁.trans c) u x) (AtlasChart.field (e₁.trans c) v x)) ∘ e₁.symm :=
            Filter.mem_of_superset ((c.open_source.inter C.inl_isOpenEmbedding.isOpen_range).mem_nhds ⟨hp, hp1⟩) fun q hq => by
              change Gform q (AtlasChart.field c u q) (AtlasChart.field c v q) =
                D₁.metric.form (e₁.symm q) (AtlasChart.field (e₁.trans c) u (e₁.symm q)) (AtlasChart.field (e₁.trans c) v (e₁.symm q))
              rw [hG_on_1 q hq.2, hpull_field₁ c hc u hq.1 hq.2, hpull_field₁ c hc v hq.1 hq.2]
          exact ((AtlasChart.metricField_smooth D₁.metric.toPseudoRiemannianMetric (e₁.trans c) hc' hp' u v).comp p
            (hsm₁_inv.contMDiffAt (e₁.open_target.mem_nhds (he₁_tgt ▸ hp1)))).congr_of_eventuallyEq hev
        · have hc' : e₂.trans c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ D₂.M := by
            apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
            · intro z hz; exact (contMDiffAt_of_mem_maximalAtlas hc hz.2).comp z (hsm₂.contMDiffAt (e₂.open_source.mem_nhds hz.1)) |>.contMDiffWithinAt
            · intro w hw; exact (hsm₂_inv.contMDiffAt (e₂.open_target.mem_nhds hw.2)).comp w (contMDiffAt_symm_of_mem_maximalAtlas hc hw.1) |>.contMDiffWithinAt
          have hp' : e₂.symm p ∈ (e₂.trans c).source := ⟨e₂.map_target (he₂_tgt.symm ▸ hp2), by simpa [e₂.right_inv (he₂_tgt.symm ▸ hp2)] using hp⟩
          have hev : (fun q => Gform q (AtlasChart.field c u q) (AtlasChart.field c v q)) =ᶠ[𝓝 p]
              (fun y => D₂.metric.form y (AtlasChart.field (e₂.trans c) u y) (AtlasChart.field (e₂.trans c) v y)) ∘ e₂.symm :=
            Filter.mem_of_superset ((c.open_source.inter C.inr_isOpenEmbedding.isOpen_range).mem_nhds ⟨hp, hp2⟩) fun q hq => by
              change Gform q (AtlasChart.field c u q) (AtlasChart.field c v q) =
                D₂.metric.form (e₂.symm q) (AtlasChart.field (e₂.trans c) u (e₂.symm q)) (AtlasChart.field (e₂.trans c) v (e₂.symm q))
              rw [hG_on_2 q hq.2, hpull_field₂ c hc u hq.1 hq.2, hpull_field₂ c hc v hq.1 hq.2]
          exact ((AtlasChart.metricField_smooth D₂.metric.toPseudoRiemannianMetric (e₂.trans c) hc' hp' u v).comp p
            (hsm₂_inv.contMDiffAt (e₂.open_target.mem_nhds (he₂_tgt.symm ▸ hp2)))).congr_of_eventuallyEq hev
      symmetric := fun p u v => by
        by_cases h1 : p ∈ range C.inl
        · rw [hG_on_1 p h1, hG_on_1 p h1]; exact D₁.metric.symmetric _ _ _
        · have h2 : p ∈ range C.inr := (C.range_inl_union_range_inr.symm ▸ mem_univ p).resolve_left h1
          rw [hG_on_2 p h2, hG_on_2 p h2]; exact D₂.metric.symmetric _ _ _
      nondegenerate := fun p u v huv => by
        by_cases h1 : p ∈ range C.inl
        · have hbij := hinv_e₁ p h1
          refine hbij.1 (D₁.metric.nondegenerate (e₁.symm p) (ContinuousLinearMap.ext fun w => ?_))
          obtain ⟨z, rfl⟩ := hbij.2 w
          rw [← hG_on_1 p h1 u z, ← hG_on_1 p h1 v z, huv]
        · have h2 : p ∈ range C.inr := (C.range_inl_union_range_inr.symm ▸ mem_univ p).resolve_left h1
          have hbij := hinv_e₂ p h2
          refine hbij.1 (D₂.metric.nondegenerate (e₂.symm p) (ContinuousLinearMap.ext fun w => ?_))
          obtain ⟨z, rfl⟩ := hbij.2 w
          rw [← hG_on_2 p h2 u z, ← hG_on_2 p h2 v z, huv]
      index_one := fun p => by
        by_cases h1 : p ∈ range C.inl
        · have hbij := hinv_e₁ p h1
          obtain ⟨t₀, ht₀, hpos⟩ := D₁.metric.index_one (e₁.symm p)
          obtain ⟨t, ht⟩ := hbij.2 t₀
          exact ⟨t, by rw [hG_on_1 p h1, ht, ht₀], fun u hu hne => by
            rw [hG_on_1 p h1]
            exact hpos _ (by rwa [hG_on_1 p h1, ht] at hu) (fun hz => hne (hbij.1 (hz.trans (map_zero _).symm)))⟩
        · have h2 : p ∈ range C.inr := (C.range_inl_union_range_inr.symm ▸ mem_univ p).resolve_left h1
          have hbij := hinv_e₂ p h2
          obtain ⟨t₀, ht₀, hpos⟩ := D₂.metric.index_one (e₂.symm p)
          obtain ⟨t, ht⟩ := hbij.2 t₀
          exact ⟨t, by rw [hG_on_2 p h2, ht, ht₀], fun u hu hne => by
            rw [hG_on_2 p h2]
            exact hpos _ (by rwa [hG_on_2 p h2, ht] at hu) (fun hz => hne (hbij.1 (hz.trans (map_zero _).symm)))⟩ }
  -- Local isometries for e₁ and e₂
  have hiso₁ : D₁.metric.IsLocalIsometry G e₁ := by
    refine ⟨hsm₁, hsm₁_inv, fun x _ v w => ?_⟩
    have h1 : e₁ x ∈ range C.inl := by rw [he₁_coe]; exact mem_range_self x
    change Gform (e₁ x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ x v) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ x w) = D₁.metric.form x v w
    rw [hG_on_1 (e₁ x) h1]
    have hinv_id : (e₁.symm : GluedSpace C → D₁.M) ∘ (e₁ : D₁.M → GluedSpace C) =ᶠ[𝓝 x] _root_.id :=
      Filter.mem_of_superset (e₁.open_source.mem_nhds (he₁_src ▸ mem_univ x)) fun z hz => e₁.left_inv hz
    have hmf (u : TangentSpace 𝓘(ℝ, V) x) :
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁.symm (e₁ x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ x u) = u := by
      have hch := mfderiv_comp_apply x
        (hsm₁_inv.contMDiffAt (e₁.open_target.mem_nhds (e₁.map_source (he₁_src ▸ mem_univ x))) |>.mdifferentiableAt (by simp))
        (hsm₁.contMDiffAt (e₁.open_source.mem_nhds (he₁_src ▸ mem_univ x)) |>.mdifferentiableAt (by simp)) u
      rw [← hch, hinv_id.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)), mfderiv_id]; rfl
    rw [hmf v, hmf w, e₁.left_inv (he₁_src ▸ mem_univ x)]
  have hiso₂ : D₂.metric.IsLocalIsometry G e₂ := by
    refine ⟨hsm₂, hsm₂_inv, fun y _ v w => ?_⟩
    have h2 : e₂ y ∈ range C.inr := by rw [he₂_coe]; exact mem_range_self y
    change Gform (e₂ y) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ y v) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ y w) = D₂.metric.form y v w
    rw [hG_on_2 (e₂ y) h2]
    have hinv_id : (e₂.symm : GluedSpace C → D₂.M) ∘ (e₂ : D₂.M → GluedSpace C) =ᶠ[𝓝 y] _root_.id :=
      Filter.mem_of_superset (e₂.open_source.mem_nhds (he₂_src ▸ mem_univ y)) fun z hz => e₂.left_inv hz
    have hmf (u : TangentSpace 𝓘(ℝ, V) y) :
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm (e₂ y) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ y u) = u := by
      have hch := mfderiv_comp_apply y
        (hsm₂_inv.contMDiffAt (e₂.open_target.mem_nhds (e₂.map_source (he₂_src ▸ mem_univ y))) |>.mdifferentiableAt (by simp))
        (hsm₂.contMDiffAt (e₂.open_source.mem_nhds (he₂_src ▸ mem_univ y)) |>.mdifferentiableAt (by simp)) u
      rw [← hch, hinv_id.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)), mfderiv_id]; rfl
    rw [hmf v, hmf w, e₂.left_inv (he₂_src ▸ mem_univ y)]
  -- Glued smooth time orientation via convex smooth section selection
  haveI : LocallyCompactSpace D₁.M := ChartedSpace.locallyCompactSpace V D₁.M
  haveI : LocallyCompactSpace D₂.M := ChartedSpace.locallyCompactSpace V D₂.M
  let X₁ := Classical.choose (CauchySplitting.exists_smooth_timelike_field D₁.orient)
  have hX₁_spec := Classical.choose_spec (CauchySplitting.exists_smooth_timelike_field D₁.orient)
  have hX₁_sm := hX₁_spec.1
  have hX₁_ft := hX₁_spec.2
  let X₂ := Classical.choose (CauchySplitting.exists_smooth_timelike_field D₂.orient)
  have hX₂_spec := Classical.choose_spec (CauchySplitting.exists_smooth_timelike_field D₂.orient)
  have hX₂_sm := hX₂_spec.1
  have hX₂_ft := hX₂_spec.2
  let f₁ (p : GluedSpace C) : TangentSpace 𝓘(ℝ, V) p :=
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ (e₁.symm p) (D₁.orient.field (e₁.symm p))
  let f₂ (p : GluedSpace C) : TangentSpace 𝓘(ℝ, V) p :=
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ (e₂.symm p) (D₂.orient.field (e₂.symm p))
  have hcompat_f12 (p : GluedSpace C) (hp1 : p ∈ range C.inl) (hp2 : p ∈ range C.inr) :
      G.form p (f₁ p) (f₂ p) < 0 := by
    obtain ⟨x, hx⟩ := hp1; obtain ⟨y, hy⟩ := hp2
    obtain ⟨hxs, hmy⟩ := (C.inl_eq_inr_iff x y).1 (hx.trans hy.symm)
    rw [show G.form p (f₁ p) (f₂ p) = Gform p (f₁ p) (f₂ p) from rfl, hG_on_2 p ⟨y, hy⟩]
    have hye : e₂.symm p = y := by rw [← hy, ← he₂_coe]; exact e₂.left_inv (he₂_src ▸ mem_univ y)
    have hxe : e₁.symm p = x := by rw [← hx, ← he₁_coe]; exact e₁.left_inv (he₁_src ▸ mem_univ x)
    have hf2_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm p (f₂ p) = D₂.orient.field (e₂.symm p) := by
      have hinv_id : (e₂.symm : GluedSpace C → D₂.M) ∘ (e₂ : D₂.M → GluedSpace C) =ᶠ[𝓝 (e₂.symm p)] _root_.id :=
        Filter.mem_of_superset (e₂.open_source.mem_nhds (he₂_src ▸ mem_univ _)) fun z hz => e₂.left_inv hz
      have hch := mfderiv_comp_apply (e₂.symm p)
        (hsm₂_inv.contMDiffAt (e₂.open_target.mem_nhds (by rw [e₂.right_inv (he₂_tgt.symm ▸ (⟨y, hy⟩ : p ∈ range C.inr))]; exact he₂_tgt.symm ▸ (⟨y, hy⟩ : p ∈ range C.inr))) |>.mdifferentiableAt (by simp))
        (hsm₂.contMDiffAt (e₂.open_source.mem_nhds (he₂_src ▸ mem_univ _)) |>.mdifferentiableAt (by simp))
        (D₂.orient.field (e₂.symm p))
      have hcg2 : ∀ {a b : GluedSpace C}, a = b → mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm a (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ (e₂.symm p) (D₂.orient.field (e₂.symm p))) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm b (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ (e₂.symm p) (D₂.orient.field (e₂.symm p))) := by
        rintro _ _ rfl; rfl
      exact (hcg2 (e₂.right_inv (he₂_tgt.symm ▸ (⟨y, hy⟩ : p ∈ range C.inr))).symm).trans (by rw [← hch, hinv_id.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)), mfderiv_id]; rfl)
    have hf1_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm p (f₁ p) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map : D₁.M → D₂.M) x (D₁.orient.field x) := by
      have hev : (e₂.symm : GluedSpace C → D₂.M) ∘ (e₁ : D₁.M → GluedSpace C) =ᶠ[𝓝 x] (C.map : D₁.M → D₂.M) := by
        filter_upwards [C.map.open_source.mem_nhds hxs] with z hz
        apply C.inr_injective
        have hrel := (C.inl_eq_inr_iff z (C.map z)).2 ⟨hz, rfl⟩
        change e₂ (e₂.symm (e₁ z)) = C.inr (C.map z)
        rw [congrFun he₁_coe z, e₂.right_inv (he₂_tgt.symm ▸ (⟨C.map z, hrel.symm⟩ : C.inl z ∈ range C.inr))]
        exact hrel
      have hch := mfderiv_comp_apply x
        (hsm₂_inv.contMDiffAt (e₂.open_target.mem_nhds (by rw [he₁_coe, hx]; exact he₂_tgt.symm ▸ (⟨y, hy⟩ : p ∈ range C.inr))) |>.mdifferentiableAt (by simp))
        (hsm₁.contMDiffAt (e₁.open_source.mem_nhds (he₁_src ▸ mem_univ x)) |>.mdifferentiableAt (by simp))
        (D₁.orient.field x)
      rw [he₁_coe, hx] at hch
      have hcg1 : ∀ {a b : D₁.M}, a = b → mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ a (D₁.orient.field a) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ b (D₁.orient.field b) := by
        rintro _ _ rfl; rfl
      have hfp1 : f₁ p = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ x (D₁.orient.field x) := hcg1 hxe
      have hch_rw : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂.symm p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ x (D₁.orient.field x)) =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ((e₂.symm : GluedSpace C → D₂.M) ∘ (e₁ : D₁.M → GluedSpace C)) x (D₁.orient.field x) := by
        exact hch.symm
      rw [hfp1, hch_rw]
      exact congrArg (fun L => L (D₁.orient.field x)) (hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)))
    rw [hf1_eq, hf2_eq, hye, ← hmy, D₂.metric.symmetric]
    exact C.preserves_orient x hxs
  have hf1_tl (p : GluedSpace C) (hp1 : p ∈ range C.inl) : G.form p (f₁ p) (f₁ p) < 0 := by
    have h := hiso₁.2.2 (e₁.symm p) (he₁_src ▸ mem_univ _) (D₁.orient.field (e₁.symm p)) (D₁.orient.field (e₁.symm p))
    rw [e₁.right_inv (he₁_tgt ▸ hp1)] at h
    exact h.trans_lt (D₁.orient.timelike _)
  have hf2_tl (p : GluedSpace C) (hp2 : p ∈ range C.inr) : G.form p (f₂ p) (f₂ p) < 0 := by
    have h := hiso₂.2.2 (e₂.symm p) (he₂_src ▸ mem_univ _) (D₂.orient.field (e₂.symm p)) (D₂.orient.field (e₂.symm p))
    rw [e₂.right_inv (he₂_tgt.symm ▸ hp2)] at h
    exact h.trans_lt (D₂.orient.timelike _)
  let cone (p : GluedSpace C) : Set (TangentSpace 𝓘(ℝ, V) p) :=
    if hp1 : p ∈ range C.inl then
      {v | G.form p v v < 0 ∧ G.form p (f₁ p) v < 0}
    else
      {v | G.form p v v < 0 ∧ G.form p (f₂ p) v < 0}
  have hcone_conv (p : GluedSpace C) : Convex ℝ (cone p) := by
    by_cases hp1 : p ∈ range C.inl
    · simp only [cone, dite_eq_left hp1]
      intro u hu v hv α β hα hβ hαβ
      by_cases hz : α = 0
      · have hβ1 : β = 1 := by linarith
        subst α; subst β; simpa using hv
      have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hz)
      have hmix := G.future_pair_nonpos (hf1_tl p hp1) ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩
      constructor
      · have heq : G.form p (α • u + β • v) (α • u + β • v) =
            α ^ 2 * G.form p u u + β ^ 2 * G.form p v v + 2 * α * β * G.form p u v := by
          simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, G.symmetric p v u]; ring
        rw [heq]; nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hαp) hu.1,
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg β) hv.1.le,
          mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * α * β) hmix]
      · simp only [map_add, map_smul, smul_eq_mul]
        linarith [mul_neg_of_pos_of_neg hαp hu.2, mul_nonpos_of_nonneg_of_nonpos hβ hv.2.le]
    · have hp2 : p ∈ range C.inr := (C.range_inl_union_range_inr.symm ▸ mem_univ p).resolve_left hp1
      simp only [cone, dite_eq_right hp1]
      intro u hu v hv α β hα hβ hαβ
      by_cases hz : α = 0
      · have hβ1 : β = 1 := by linarith
        subst α; subst β; simpa using hv
      have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hz)
      have hmix := G.future_pair_nonpos (hf2_tl p hp2) ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩
      constructor
      · have heq : G.form p (α • u + β • v) (α • u + β • v) =
            α ^ 2 * G.form p u u + β ^ 2 * G.form p v v + 2 * α * β * G.form p u v := by
          simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, G.symmetric p v u]; ring
        rw [heq]; nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hαp) hu.1,
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg β) hv.1.le,
          mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * α * β) hmix]
      · simp only [map_add, map_smul, smul_eq_mul]
        linarith [mul_neg_of_pos_of_neg hαp hu.2, mul_nonpos_of_nonneg_of_nonpos hβ hv.2.le]
  have hlocal_sec (p : GluedSpace C) :
      ∃ U ∈ 𝓝 p, ∃ s : (q : GluedSpace C) → TangentSpace 𝓘(ℝ, V) q,
        ContMDiffOn 𝓘(ℝ, V) (𝓘(ℝ, V)).tangent ∞ (fun q => TotalSpace.mk' V q (s q)) U ∧
          ∀ q ∈ U, s q ∈ cone q := by
    by_cases hp1 : p ∈ range C.inl
    · refine ⟨range C.inl, C.inl_isOpenEmbedding.isOpen_range.mem_nhds hp1,
        fun q => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ (e₁.symm q) (X₁ (e₁.symm q)), ?_, fun q hq => ?_⟩
      · intro q hq
        have h1 := ((hsm₁.contMDiffAt (e₁.open_source.mem_nhds (he₁_src ▸ mem_univ (e₁.symm q)))).contMDiffAt_tangentMap (by simp)).comp q
          ((hX₁_sm (e₁.symm q)).comp q (hsm₁_inv.contMDiffAt (e₁.open_target.mem_nhds (he₁_tgt ▸ hq))))
        refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [C.inl_isOpenEmbedding.isOpen_range.mem_nhds hq] with r hr
        exact TotalSpace.ext (e₁.right_inv (he₁_tgt ▸ hr)).symm HEq.rfl
      · simp only [cone, dite_eq_left hq]
        have hp' := hiso₁.2.2 (e₁.symm q) (he₁_src ▸ mem_univ _)
        have heq_q : e₁ (e₁.symm q) = q := e₁.right_inv (he₁_tgt ▸ hq)
        exact ⟨by have h := hp' (X₁ (e₁.symm q)) (X₁ (e₁.symm q)); rw [heq_q] at h; exact h.trans_lt (hX₁_ft _).1,
               by have h := hp' (D₁.orient.field (e₁.symm q)) (X₁ (e₁.symm q)); rw [heq_q] at h; exact h.trans_lt (hX₁_ft _).2⟩
    · have hp2 : p ∈ range C.inr := (C.range_inl_union_range_inr.symm ▸ mem_univ p).resolve_left hp1
      refine ⟨range C.inr, C.inr_isOpenEmbedding.isOpen_range.mem_nhds hp2,
        fun q => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ (e₂.symm q) (X₂ (e₂.symm q)), ?_, fun q hq => ?_⟩
      · intro q hq
        have h1 := ((hsm₂.contMDiffAt (e₂.open_source.mem_nhds (he₂_src ▸ mem_univ (e₂.symm q)))).contMDiffAt_tangentMap (by simp)).comp q
          ((hX₂_sm (e₂.symm q)).comp q (hsm₂_inv.contMDiffAt (e₂.open_target.mem_nhds (he₂_tgt ▸ hq))))
        refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [C.inr_isOpenEmbedding.isOpen_range.mem_nhds hq] with r hr
        exact TotalSpace.ext (e₂.right_inv (he₂_tgt ▸ hr)).symm HEq.rfl
      · have hpair_f2 : G.form q (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ (e₂.symm q) (X₂ (e₂.symm q)))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ (e₂.symm q) (X₂ (e₂.symm q))) < 0 ∧
            G.form q (f₂ q) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ (e₂.symm q) (X₂ (e₂.symm q))) < 0 := by
          have hp' := hiso₂.2.2 (e₂.symm q) (he₂_src ▸ mem_univ _)
          have heq_q : e₂ (e₂.symm q) = q := e₂.right_inv (he₂_tgt ▸ hq)
          exact ⟨by have h := hp' (X₂ (e₂.symm q)) (X₂ (e₂.symm q)); rw [heq_q] at h; exact h.trans_lt (hX₂_ft _).1,
                 by have h := hp' (D₂.orient.field (e₂.symm q)) (X₂ (e₂.symm q)); rw [heq_q] at h; exact h.trans_lt (hX₂_ft _).2⟩
        by_cases hq1 : q ∈ range C.inl
        · simp only [cone, dite_eq_left hq1]
          refine ⟨hpair_f2.1, ?_⟩
          by_contra hge
          push Not at hge
          -- Use cone positivity in the opposite component
          have h12 := hcompat_f12 q hq1 hq
          let w : TangentSpace 𝓘(ℝ, V) q := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ (e₂.symm q) (X₂ (e₂.symm q))
          have hcontra : ¬ (0 ≤ G.form q (f₁ q) w) := fun hnn => by
            have hneg_w : G.form q (f₁ q) (-w) ≤ 0 := by
              have := (G.form q (f₁ q)).map_neg w; linarith
            have hw_neg_tl : G.form q (-w) (-w) ≤ 0 := by
              rw [(G.form q).map_neg w, neg_apply, (G.form q w).map_neg w, neg_neg]
              exact hpair_f2.1.le
            have hm := G.future_pair_nonpos (hf1_tl q hq1) ⟨hw_neg_tl, hneg_w⟩ ⟨(hf2_tl q hq).le, h12.le⟩
            rw [(G.form q).map_neg w, neg_apply, G.symmetric q w (f₂ q)] at hm
            linarith [hpair_f2.2]
          exact hcontra hge
        · simp only [cone, dite_eq_right hq1]; exact hpair_f2
  have hX_ex := exists_contMDiffSection_forall_mem_convex_of_local
    (n := (⊤ : ℕ∞)) 𝓘(ℝ, V) (TangentSpace 𝓘(ℝ, V) : GluedSpace C → Type _) cone hcone_conv hlocal_sec
  let X_gl := Classical.choose hX_ex
  have hX_gl := Classical.choose_spec hX_ex
  let T : TimeOrientation G :=
    { field := fun p => X_gl p
      continuous := X_gl.contMDiff.continuous
      timelike := fun p => by
        have h := hX_gl p
        by_cases hp1 : p ∈ range C.inl
        · simp only [cone, dite_eq_left hp1] at h; exact h.1
        · simp only [cone, dite_eq_right hp1] at h; exact h.1 }
  have hori₁ : D₁.orient.Preserves T e₁ := fun x _ => by
    have hp1 : e₁ x ∈ range C.inl := by rw [he₁_coe]; exact mem_range_self x
    have h := hX_gl (e₁ x)
    simp only [cone, dite_eq_left hp1] at h
    have heq_f : f₁ (e₁ x) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ x (D₁.orient.field x) := by
      have hcg : ∀ {a b : D₁.M}, a = b → mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ a (D₁.orient.field a) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ b (D₁.orient.field b) := by
        rintro _ _ rfl; rfl
      exact hcg (e₁.left_inv (he₁_src ▸ mem_univ x))
    rw [heq_f] at h
    rw [G.symmetric]; exact h.2
  have hori₂ : D₂.orient.Preserves T e₂ := fun y _ => by
    have hp2 : e₂ y ∈ range C.inr := by rw [he₂_coe]; exact mem_range_self y
    have h := hX_gl (e₂ y)
    have heq_f : f₂ (e₂ y) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ y (D₂.orient.field y) := by
      have hcg : ∀ {a b : D₂.M}, a = b → mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ a (D₂.orient.field a) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ b (D₂.orient.field b) := by
        rintro _ _ rfl; rfl
      exact hcg (e₂.left_inv (he₂_src ▸ mem_univ y))
    by_cases hp1 : e₂ y ∈ range C.inl
    · simp only [cone, dite_eq_left hp1] at h
      by_contra hge
      push Not at hge
      have hneg := G.future_pair_nonpos (hf2_tl (e₂ y) hp2)
        ⟨by change G.form (e₂ y) (-X_gl (e₂ y)) (-X_gl (e₂ y)) ≤ 0; rw [map_neg, map_neg, neg_apply, neg_neg]; exact h.1.le,
         by rw [map_neg, G.symmetric, heq_f]; linarith⟩
        ⟨(hf1_tl (e₂ y) hp1).le, by rw [G.symmetric]; exact (hcompat_f12 (e₂ y) hp1 hp2).le⟩
      rw [map_neg, neg_apply, G.symmetric (e₂ y) (X_gl (e₂ y))] at hneg
      linarith [h.2]
    · simp only [cone, dite_eq_right hp1] at h
      rw [heq_f] at h
      rw [G.symmetric]; exact h.2
  -- Transport marking from D₁
  obtain ⟨m, hm_map, hm_norm, hfut, hfirst, hsecond⟩ :=
    transportMarking D₁ C.inl_isOpenEmbedding hiso₁ hori₁
  have hmark_2 (s : S) : C.inr (D₂.marking.map s) = m.map s := by
    rw [hm_map]
    exact ((C.inl_eq_inr_iff _ _).2 ⟨C.marking_sub (mem_range_self s), C.fixes_marking s⟩).symm
  have hnorm_2 (s : S) :
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) C.inr (D₂.marking.map s) (D₂.marking.normal s) = m.normal s := by
    rw [hm_norm]
    have hcomp_eq : (e₂ : D₂.M → GluedSpace C) ∘ (C.map : D₁.M → D₂.M) =ᶠ[𝓝 (D₁.marking.map s)] (e₁ : D₁.M → GluedSpace C) := by
      filter_upwards [C.map.open_source.mem_nhds (C.marking_sub (mem_range_self s))] with x hx
      exact ((C.inl_eq_inr_iff x (C.map x)).2 ⟨hx, rfl⟩).symm
    have hch := mfderiv_comp_apply (D₁.marking.map s)
      (hsm₂.contMDiffAt (e₂.open_source.mem_nhds (he₂_src ▸ mem_univ _)) |>.mdifferentiableAt (by simp))
      (C.isometry.1.contMDiffAt (C.map.open_source.mem_nhds (C.marking_sub (mem_range_self s))) |>.mdifferentiableAt (by simp))
      (D₁.marking.normal s)
    have hmf := congrArg (fun L => L (D₁.marking.normal s)) (hcomp_eq.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)))
    rw [he₂_coe] at hch hmf
    have h1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) C.inr (C.map (D₁.marking.map s)) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) C.map (D₁.marking.map s) (D₁.marking.normal s)) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) C.inl (D₁.marking.map s) (D₁.marking.normal s) := by
      rw [he₁_coe] at hmf; exact hch.symm.trans hmf
    have hcg : ∀ {p q : D₂.M} (hp : p = q) (v : TangentSpace 𝓘(ℝ, V) p),
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) C.inr p v = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) C.inr q (tangentSpaceCast 𝓘(ℝ, V) p q v) := by
      rintro _ _ rfl _; rfl
    have h2 := hcg (C.fixes_marking s) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) C.map (D₁.marking.map s) (D₁.marking.normal s))
    have h3 : tangentSpaceCast 𝓘(ℝ, V) (C.map (D₁.marking.map s)) (D₂.marking.map s)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) C.map (D₁.marking.map s) (D₁.marking.normal s)) = D₂.marking.normal s :=
      C.fixes_normal s
    exact (h2.trans (congrArg _ h3)).symm.trans h1
  -- Apply gh_of_cauchy_cover with ι := Bool
  let Dfam : Bool → GHDevelopment.{uM, uX, uS, uV} a V := fun b => if b then D₂ else D₁
  let embfam : ∀ b : Bool, (Dfam b).M → GluedSpace C := fun b =>
    match b with
    | false => C.inl
    | true => C.inr
  have hopenfam : ∀ b : Bool, Topology.IsOpenEmbedding (embfam b) := fun b => by
    cases b with
    | false => exact C.inl_isOpenEmbedding
    | true => exact C.inr_isOpenEmbedding
  have hcovfam : ⋃ b : Bool, range (embfam b) = univ := by
    ext p; simp only [mem_iUnion, mem_univ, iff_true]
    rcases C.range_inl_union_range_inr.symm ▸ mem_univ p with h1 | h2
    · exact ⟨false, h1⟩
    · exact ⟨true, h2⟩
  have hisofam : ∀ b : Bool, (Dfam b).metric.IsLocalIsometry G ((hopenfam b).toOpenPartialHomeomorph _) := fun b => by
    cases b with
    | false => exact hiso₁
    | true => exact hiso₂
  have horifam : ∀ b : Bool, (Dfam b).orient.Preserves T ((hopenfam b).toOpenPartialHomeomorph _) := fun b => by
    cases b with
    | false => exact hori₁
    | true => exact hori₂
  have hmarkfam : ∀ (b : Bool) (s : S), embfam b ((Dfam b).marking.map s) = m.map s := fun b s => by
    cases b with
    | false => simp [Dfam, embfam, hm_map]
    | true => exact hmark_2 s
  have hF_compat : ∀ (i j : Bool) (x : (Dfam i).M) (y : (Dfam j).M), embfam i x = embfam j y →
      (x ∈ (Dfam i).orient.chronologicalFuture (range (Dfam i).marking.map) ↔
       y ∈ (Dfam j).orient.chronologicalFuture (range (Dfam j).marking.map)) := fun i j x y hxy => by
    cases i <;> cases j
    · cases C.inl_injective hxy; exact Iff.rfl
    · obtain ⟨hxs, hmy⟩ := (C.inl_eq_inr_iff x y).1 hxy
      rw [← hmy]; exact (C.mem_chronological_iff hxs).1
    · obtain ⟨hys, hmx⟩ := (C.inl_eq_inr_iff y x).1 hxy.symm
      rw [← hmx]; exact (C.mem_chronological_iff hys).1.symm
    · cases C.inr_injective hxy; exact Iff.rfl
  have hP_compat : ∀ (i j : Bool) (x : (Dfam i).M) (y : (Dfam j).M), embfam i x = embfam j y →
      (x ∈ (Dfam i).orient.chronologicalPast (range (Dfam i).marking.map) ↔
       y ∈ (Dfam j).orient.chronologicalPast (range (Dfam j).marking.map)) := fun i j x y hxy => by
    cases i <;> cases j
    · cases C.inl_injective hxy; exact Iff.rfl
    · obtain ⟨hxs, hmy⟩ := (C.inl_eq_inr_iff x y).1 hxy
      rw [← hmy]; exact (C.mem_chronological_iff hxs).2
    · obtain ⟨hys, hmx⟩ := (C.inl_eq_inr_iff y x).1 hxy.symm
      rw [← hmx]; exact (C.mem_chronological_iff hys).2.symm
    · cases C.inr_injective hxy; exact Iff.rfl
  let D := gh_of_cauchy_cover (GluedSpace C) G T m hfut hfirst hsecond
    Dfam embfam hopenfam hcovfam hisofam horifam hmarkfam hF_compat hP_compat
  refine ⟨D, C.inl, C.inr,
    { openEmbedding := C.inl_isOpenEmbedding
      isometry := hiso₁
      preserves_orient := hori₁
      fixes_marking := fun s => (congrFun hm_map s).symm
      fixes_normal := fun s => (hm_norm s).symm },
    { openEmbedding := C.inr_isOpenEmbedding
      isometry := hiso₂
      preserves_orient := hori₂
      fixes_marking := hmark_2
      fixes_normal := hnorm_2 }⟩

end GluedDevelopment

end
end TruthMines.Core.Geometry.Lorentzian.MGHD

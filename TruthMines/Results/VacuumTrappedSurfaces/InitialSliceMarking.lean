module

public import TruthMines.Results.VacuumTrappedSurfaces.GluedVacuumMetric

/-! # The actual initial-slice embedding and its smooth time direction -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Finset Bundle Topology
open scoped ContDiff Manifold Topology
open TruthMines.BlackHoleUniqueness TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
namespace TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]

/-- The genuine inclusion of the whole initial slice into the open spacetime. -/
def wholeSlice (N : TopologicalSpace.Opens (ℝ × S)) (sub : ∀ s : S, ((0:ℝ),s)∈N) (s : S) : N :=
  ⟨(0,s),sub s⟩

/-- This inclusion is a smooth embedding with the true time complement. -/
theorem wholeSlice_embedded (N : TopologicalSpace.Opens (ℝ × S)) (sub : ∀ s : S, ((0:ℝ),s)∈N) :
    Manifold.IsSmoothEmbedding I₃ I₄ ∞ (wholeSlice N sub) := by
  let f := wholeSlice N sub
  have he : IsEmbedding f := by
    apply (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : N → ℝ × S))).mp
    exact isEmbedding_prodMkRight (0:ℝ)
  have hi : Manifold.IsImmersionOfComplement ℝ I₃ I₄ ∞ f := by
    intro s
    let L := (ContinuousLinearEquiv.prodComm ℝ Vec3 ℝ).trans splitChart.symm
    apply Manifold.IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt he.continuous.continuousAt L
    intro y hy
    have E := (extChartAt I₃ s).right_inv hy
    change chartAt Vec3 s ((extChartAt I₃ s).symm y) = y at E
    change splitChart.symm (0,chartAt Vec3 s ((extChartAt I₃ s).symm y)) = splitChart.symm (0,y)
    rw [E]
  exact ⟨hi.isImmersion,he⟩

/-- The global time direction is the pulled-back coordinate time vector in
the preferred product chart. The next lemma proves independence and smoothness. -/
def wholeTime (N : TopologicalSpace.Opens (ℝ × S)) (q : N) : TangentSpace I₄ q :=
  AtlasChart.field (chartAt Vec4 q) (basisVec4 0) q

/-- A time-independent spatial change of chart leaves the actual tangent
time direction unchanged, including on open-subtype restrictions. -/
theorem wholeTime_eq (N : TopologicalSpace.Opens (ℝ × S)) (hn : Nonempty N) (q : N)
    (c : OpenPartialHomeomorph S Vec3) (hc : c∈atlas Vec3 S) (hq : q.val.2∈c.source) :
    wholeTime N q = AtlasChart.field ((productChart c).subtypeRestr hn) (basisVec4 0) q := by
  let d := chartAt Vec3 q.val.2
  let C := chartAt Vec4 q
  let D := (productChart c).subtypeRestr hn
  let e := d.symm.trans c
  let F := liftSpatial e
  have hC : C ∈ IsManifold.maximalAtlas I₄ ∞ N := IsManifold.chart_mem_maximalAtlas _
  have hD : D ∈ IsManifold.maximalAtlas I₄ ∞ N :=
    StructureGroupoid.subtypeRestr_mem_maximalAtlas (G := contDiffGroupoid ∞ I₄) (⟨c,hc,rfl⟩ : productChart c∈atlas Vec4 (ℝ × S)) hn
  have qC : q∈C.source := mem_chart_source Vec4 q
  have qD : q∈D.source := by
    change q∈((productChart c).subtypeRestr hn).source
    rw [OpenPartialHomeomorph.subtypeRestr_source,productChart_source,Set.mem_preimage]
    exact hq
  have qd : q.val.2∈d.source := mem_chart_source Vec3 _
  have ed : d (q.val.2)∈e.source := by
    refine ⟨d.map_source qd,?_⟩
    change d.symm (d q.val.2) ∈ c.source
    rw [d.left_inv qd]
    exact hq
  have Cq : (splitChart (C q)).2 = d q.val.2 := by
    change (splitChart (splitChart.symm (q.val.1,d q.val.2))).2 = _
    rw [splitChart.apply_symm_apply]
  have sm := initialTransition_smooth d c (IsManifold.chart_mem_maximalAtlas _) (IsManifold.subset_maximalAtlas hc)
  have diff : DifferentiableAt ℝ (e : Vec3 → Vec3) (splitChart (C q)).2 :=
    Cq.symm ▸ ((sm.contDiffAt (e.open_source.mem_nhds ed)).differentiableAt (by simp))
  have xC : ∀ x∈C.source, x.val.2∈d.source := by
    intro x hx
    change x∈((productChart d).subtypeRestr ⟨q⟩).source at hx
    rw [OpenPartialHomeomorph.subtypeRestr_source,productChart_source] at hx
    exact hx
  have comp : (F ∘ (C : N → Vec4)) =ᶠ[𝓝 q] (D : N → Vec4) := by
    filter_upwards [C.open_source.mem_nhds qC] with x hx
    change splitChart.symm ((splitChart (splitChart.symm (x.val.1,d x.val.2))).1,
      c (d.symm ((splitChart (splitChart.symm (x.val.1,d x.val.2))).2))) = splitChart.symm (x.val.1,c x.val.2)
    rw [splitChart.apply_symm_apply,d.left_inv (xC x hx)]
  apply (AtlasChart.deriv_invertible D hD qD).injective
  rw [AtlasChart.push_field D hD _ qD]
  let t := wholeTime N q
  have chain := mfderiv_comp_apply (g := F) (f := (C : N → Vec4)) q
    (liftSpatial_hasFDerivAt diff).differentiableAt.mdifferentiableAt
    ((contMDiffAt_of_mem_maximalAtlas hC qC).mdifferentiableAt (by simp)) t
  rw [comp.mfderiv_eq (I := I₄) (I' := I₄),mfderiv_eq_fderiv] at chain
  have push : mfderiv I₄ I₄ C q t = basisVec4 0 := AtlasChart.push_field C hC _ qC
  rw [push] at chain
  change mfderiv I₄ I₄ D q t = fderiv ℝ (liftSpatial e) (C q) (basisVec4 0) at chain
  rw [chain,liftSpatial_derivative diff,basisVec4,split_time_axis,map_zero,←split_time_axis,splitChart.symm_apply_apply]

/-- The genuine global time direction is a smooth tangent field on the
whole open spacetime. -/
theorem wholeTime_smooth (N : TopologicalSpace.Opens (ℝ × S)) (hn : Nonempty N) :
    ContMDiff I₄ (I₄).tangent ∞ (fun q : N => TotalSpace.mk' Vec4 q (wholeTime N q)) := by
  intro q
  let c := chartAt Vec3 q.val.2
  let C := (productChart c).subtypeRestr hn
  have hc : c∈atlas Vec3 S := chart_mem_atlas _ _
  have hC : C ∈ IsManifold.maximalAtlas I₄ ∞ N :=
    StructureGroupoid.subtypeRestr_mem_maximalAtlas (G := contDiffGroupoid ∞ I₄) (⟨c,hc,rfl⟩ : productChart c∈atlas Vec4 (ℝ × S)) hn
  have qC : q∈C.source := by
    change q∈((productChart c).subtypeRestr hn).source
    rw [OpenPartialHomeomorph.subtypeRestr_source,productChart_source,Set.mem_preimage]
    exact mem_chart_source Vec3 _
  apply (AtlasChart.field_smooth C hC (basisVec4 0) qC).congr_of_eventuallyEq
  filter_upwards [C.open_source.mem_nhds qC] with x hx
  have xC : x.val.2∈c.source := by
    change x∈((productChart c).subtypeRestr hn).source at hx
    rw [OpenPartialHomeomorph.subtypeRestr_source,productChart_source,Set.mem_preimage] at hx
    exact hx
  rw [wholeTime_eq N hn x c hc xC]

/-- The true derivative of the slice in an arbitrary actual product chart
has zero time component and the actual derivative of the spatial chart. -/
theorem wholeSlice_push (N : TopologicalSpace.Opens (ℝ × S)) (hn : Nonempty N)
    (sub : ∀ s : S, ((0:ℝ),s)∈N) (c : OpenPartialHomeomorph S Vec3) (hc : c∈atlas Vec3 S)
    (s : S) (hs : s∈c.source) (v : TangentSpace I₃ s) :
    mfderiv I₄ I₄ ((productChart c).subtypeRestr hn) (wholeSlice N sub s)
      (mfderiv I₃ I₄ (wholeSlice N sub) s v) = splitChart.symm (0,mfderiv I₃ I₃ c s v) := by
  let C := (productChart c).subtypeRestr hn
  let f := wholeSlice N sub
  have hC : C ∈ IsManifold.maximalAtlas I₄ ∞ N :=
    StructureGroupoid.subtypeRestr_mem_maximalAtlas (G := contDiffGroupoid ∞ I₄) (⟨c,hc,rfl⟩ : productChart c∈atlas Vec4 (ℝ × S)) hn
  have fC : f s∈C.source := by
    change wholeSlice N sub s∈((productChart c).subtypeRestr hn).source
    rw [OpenPartialHomeomorph.subtypeRestr_source,productChart_source,Set.mem_preimage]
    exact hs
  have h := mfderiv_comp_apply (g := (C : N → Vec4)) (f := f) s
    ((contMDiffAt_of_mem_maximalAtlas hC fC).mdifferentiableAt (by simp))
    ((wholeSlice_embedded N sub).contMDiff.contMDiffAt.mdifferentiableAt (by simp)) v
  let L : Vec3 →L[ℝ] Vec4 := splitChart.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Vec3)
  have comp : ((C : N → Vec4) ∘ f) = (L : Vec3 → Vec4) ∘ c := rfl
  have hcM : c∈IsManifold.maximalAtlas I₃ ∞ S := IsManifold.subset_maximalAtlas hc
  have hL : MDifferentiableAt I₃ I₄ (L : Vec3 → Vec4) (c s) := L.differentiableAt.mdifferentiableAt
  have hd := (contMDiffAt_of_mem_maximalAtlas hcM hs).mdifferentiableAt (by simp)
  rw [comp,mfderiv_comp_apply s hL hd,mfderiv_eq_fderiv,L.fderiv] at h
  exact h.symm

/-- The actual spatial atlas frame pushes to the corresponding ambient
spacelike coordinate frame at all points of the initial slice. -/
theorem wholeSlice_frame (N : TopologicalSpace.Opens (ℝ × S)) (hn : Nonempty N)
    (sub : ∀ s : S, ((0:ℝ),s)∈N) (c : OpenPartialHomeomorph S Vec3) (hc : c∈atlas Vec3 S)
    (s : S) (hs : s∈c.source) (j : Fin 3) :
    mfderiv I₃ I₄ (wholeSlice N sub) s (AtlasChart.field c (basisVec3 j) s) =
      AtlasChart.field ((productChart c).subtypeRestr hn) (basisVec4 j.succ) (wholeSlice N sub s) := by
  let C := (productChart c).subtypeRestr hn
  have hC : C ∈ IsManifold.maximalAtlas I₄ ∞ N :=
    StructureGroupoid.subtypeRestr_mem_maximalAtlas (G := contDiffGroupoid ∞ I₄) (⟨c,hc,rfl⟩ : productChart c∈atlas Vec4 (ℝ × S)) hn
  have fC : wholeSlice N sub s∈C.source := by
    change wholeSlice N sub s∈((productChart c).subtypeRestr hn).source
    rw [OpenPartialHomeomorph.subtypeRestr_source,productChart_source,Set.mem_preimage]
    exact hs
  apply (AtlasChart.deriv_invertible C hC fC).injective
  rw [wholeSlice_push N hn sub c hc s hs,AtlasChart.push_field c (IsManifold.subset_maximalAtlas hc) _ hs,
    AtlasChart.push_field C hC _ fC]
  apply splitChart.injective
  rw [splitChart.apply_symm_apply,basisVec4,split_spatial_axis]
  rfl

end TruthMines.VacuumTrappedSurfaces.CoordinateGaussian

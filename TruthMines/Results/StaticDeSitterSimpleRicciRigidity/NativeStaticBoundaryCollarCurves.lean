/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticNativeBoundaryCollar
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticInteriorFlow

/-! # Literal manifold integral curves in the native collar -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Bundle
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {N : Type*} [TopologicalSpace N] [ChartedSpace HalfSpace3 N] [IsManifold I3 ∞ N]
local notation "I₀" => 𝓘(ℝ,Euc3)

namespace StaticInterior
/-- Lift an actual smooth germ to the genuine open interior atlas. -/
theorem contMDiffAt_of_val
    {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P]
    {I : ModelWithCorners ℝ E H} {n : ℕ∞ω} (hn : n≤∞)
    {f : P→StaticInterior N} {x : P}
    (hf : ContMDiffAt I I3 n (StaticInterior.val ∘ f) x) :
    ContMDiffAt I I₀ n f x := by
  let p := f x
  let c := interiorChart p
  let d := chartAt HalfSpace3 (val p)
  have hc : c∈IsManifold.maximalAtlas I₀ n (StaticInterior N) :=
    IsManifold.maximalAtlas_subset_of_le hn (IsManifold.chart_mem_maximalAtlas p)
  have hd : d∈IsManifold.maximalAtlas I3 n N :=
    IsManifold.maximalAtlas_subset_of_le hn (IsManifold.chart_mem_maximalAtlas (val p))
  have hp : val p∈d.source := mem_chart_source _ _
  have hpc : c p∈c.target := c.map_source (interiorChart_mem_source p)
  have hEq : f=ᶠ[𝓝 x] c.symm ∘ ((d.extend I3)∘val∘f) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hp)] with y hy
    have hs : f y∈c.source := hy
    exact (c.left_inv hs).symm
  have hD := (d.contMDiffAt_extend hd hp).comp x hf
  have hC := (contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt (c.open_target.mem_nhds hpc)
  exact (hC.comp x hD).congr_of_eventuallyEq hEq

def liftPoint (p : StaticInterior N) (q : N) : StaticInterior N := by
  classical
  exact if h : q∈I3.interior N then ⟨q,h⟩ else p

omit [IsManifold I3 ∞ N] in
theorem liftPoint_val (p : StaticInterior N) {q : N} (hq : q∈I3.interior N) :
    val (liftPoint p q)=q := by simp [liftPoint,hq,val]

end StaticInterior

namespace NativeBoundaryCollar
variable {p : N} {Y : PseudoRiemannianMetric.TangentField I3 N} (C : NativeBoundaryCollar p Y)

omit [IsManifold I3 ∞ N] in
theorem exists_rect : ∃ r>0, r≤C.radius ∧ ball (0,C.b) r⊆C.model.source := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (C.model.open_source.mem_nhds C.center_mem)
  exact ⟨min r C.radius,lt_min hr C.radius_pos,min_le_right _ _,
    (ball_subset_ball (min_le_left _ _)).trans hs⟩

omit [IsManifold I3 ∞ N] in
theorem coord_center : C.coord p=(0,C.b) := by
  have hh := C.coord_point (0,C.b) C.domain_center
  exact Eq.trans (congrArg C.coord C.point_center.symm) hh

omit [IsManifold I3 ∞ N] in
theorem point_curve_coordinate_derivative {z : CollarCoord}
    (hz : z∈C.domain) :
    HasDerivAt (fun t=>halfSpacePack.symm (C.model (t,z.2)))
      (halfSpaceChartVelocity C.chart Y (C.point z)) z.1 := by
  have h := halfSpacePack.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z.1
    (C.model_velocity z (C.source_sub hz.1) hz.2.1)
  change HasDerivAt (fun t=>halfSpacePack.symm (C.model (t,z.2)))
    (halfSpacePack.symm (halfSpacePack (halfSpaceChartVelocity C.chart Y (C.point z)))) z.1 at h
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

omit [IsManifold I3 ∞ N] in
theorem point_curve_interior_C1 {z : CollarCoord} (hz : z∈C.domain) (ht : 0<z.1) :
    ContMDiffAt 𝓘(ℝ,ℝ) I3 1 (fun t=>C.point (t,z.2)) z.1 := by
  let a := halfSpacePack.symm (C.model z)
  let w : ℝ→Euc3 := fun t=>halfSpacePack.symm (C.model (t,z.2))
  have ha : a∈(C.chart.extend I3).target := C.model_target z (C.source_sub hz.1) ht.le
  have haI : a∈interior (range I3) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    change 0<a 0
    have he : a 0=(C.model z).1 := by rw [←halfSpacePack_fst, show halfSpacePack a=C.model z from halfSpacePack.apply_symm_apply _]
    rw [he]
    exact (C.model_sign z (C.source_sub hz.1)).2.mpr ht
  have haO : (C.chart.extend I3).target∈𝓝 a := by
    rw [C.chart.extend_target]
    refine inter_mem ?_ (mem_interior_iff_mem_nhds.mp haI)
    have haT : a∈I3.symm ⁻¹' C.chart.target ∩ range I3 := by
      rw [← C.chart.extend_target]
      exact ha
    exact I3.continuous_symm.continuousAt.preimage_mem_nhds (C.chart.open_target.mem_nhds haT.1)
  have hC : ContMDiffAt I₀ I3 1 (C.chart.extend I3).symm a := by
    have he := contMDiffOn_extend_symm (I:=I3)
      (IsManifold.maximalAtlas_subset_of_le (by simp : (1:ℕ∞ω)≤∞) C.chart_atlas)
    rw [←C.chart.extend_target'] at he
    exact he.contMDiffAt haO
  have hw : ContDiffAt ℝ 1 w z.1 := by
    have hC1 := C.model_C1.contDiffAt (isOpen_ball.mem_nhds (C.source_sub hz.1))
    have hS : ContDiffAt ℝ 1 (fun t : ℝ=>(t,z.2)) z.1 :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    exact halfSpacePack.symm.contDiff.contDiffAt.comp z.1 (hC1.comp z.1 hS)
  exact hC.comp z.1 hw.contMDiffAt

omit [IsManifold I3 ∞ N] in
theorem point_curve_interior_velocity {z : CollarCoord} (hz : z∈C.domain) (ht : 0<z.1) :
    mfderiv 𝓘(ℝ,ℝ) I3 (fun t=>C.point (t,z.2)) z.1 (1:ℝ)=Y (C.point z) := by
  let q := C.point z
  let a := halfSpacePack.symm (C.model z)
  let w : ℝ→Euc3 := fun t=>halfSpacePack.symm (C.model (t,z.2))
  have ha : a∈(C.chart.extend I3).target := C.model_target z (C.source_sub hz.1) ht.le
  have haI : a∈interior (range I3) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    change 0<a 0
    have he : a 0=(C.model z).1 := by rw [←halfSpacePack_fst, show halfSpacePack a=C.model z from halfSpacePack.apply_symm_apply _]
    rw [he]
    exact (C.model_sign z (C.source_sub hz.1)).2.mpr ht
  have he1 := IsManifold.maximalAtlas_subset_of_le (by simp : (1:ℕ∞ω)≤∞) C.chart_atlas
  have hI := (mdifferentiableWithinAt_extend_symm he1 ha).mdifferentiableAt
    (mem_interior_iff_mem_nhds.mp haI)
  have hD := C.point_curve_coordinate_derivative hz
  have hw : mfderiv 𝓘(ℝ,ℝ) I₀ w z.1 (1:ℝ)=halfSpaceChartVelocity C.chart Y q := by
    rw [mfderiv_eq_fderiv,hD.hasFDerivAt.fderiv]
    change (1:ℝ) • halfSpaceChartVelocity C.chart Y q=_
    exact one_smul _ _
  change mfderiv 𝓘(ℝ,ℝ) I3 ((C.chart.extend I3).symm ∘ w) z.1 (1:ℝ)=Y q
  rw [mfderiv_comp z.1 hI hD.differentiableAt.mdifferentiableAt]
  change mfderiv I₀ I3 (C.chart.extend I3).symm a (mfderiv 𝓘(ℝ,ℝ) I₀ w z.1 (1:ℝ))=_
  rw [hw,←mfderivWithin_eq_mfderiv (I3.uniqueMDiffOn _ (interior_subset haI)) hI]
  have hc := C.point_chart z hz
  have hqa : C.chart.extend I3 q=a := by
    apply halfSpacePack.injective
    rw [show halfSpacePack a=C.model z from halfSpacePack.apply_symm_apply _]
    exact hc.2
  rw [←hqa]
  unfold halfSpaceChartVelocity
  have hh := congrArg (fun D=>D (Y q))
    (mfderivWithin_extend_symm_comp_mfderiv_extend' he1 hc.1)
  exact hh

/-- A local integral curve viewed in the genuine boundaryless interior.
    No value outside the admitted positive slice is used. -/
def interiorCurve (p₀ : StaticInterior N) (y : HalfSpaceTangentialEuc) : ℝ→StaticInterior N :=
  fun t=>StaticInterior.liftPoint p₀ (C.point (t,y))

omit [IsManifold I3 ∞ N] in
theorem interiorCurve_val (p₀ : StaticInterior N) {z : CollarCoord}
    (hz : z∈C.domain) (ht : 0<z.1) :
    StaticInterior.val (C.interiorCurve p₀ z.2 z.1)=C.point z :=
  StaticInterior.liftPoint_val _ ((C.point_interior_iff z hz).mpr ht)

theorem interiorCurve_integral (p₀ : StaticInterior N) {z : CollarCoord}
    (hz : z∈C.domain) (ht : 0<z.1) :
    HasMFDerivAt 𝓘(ℝ,ℝ) I₀ (C.interiorCurve p₀ z.2) z.1
      ((1:ℝ→L[ℝ]ℝ).smulRight (StaticInterior.field Y (C.interiorCurve p₀ z.2 z.1))) := by
  let f := C.interiorCurve p₀ z.2
  let g : ℝ→N := fun t=>C.point (t,z.2)
  have hmap : ∀ᶠ t in 𝓝 z.1, (t,z.2)∈C.domain ∧ 0<t := by
    have hs := (continuous_id.prodMk continuous_const).continuousAt (x:=z.1).preimage_mem_nhds
      (C.model.open_source.mem_nhds hz.1)
    filter_upwards [hs,Ioi_mem_nhds ht] with t hs ht
    exact ⟨⟨hs,ht.le,mem_univ _⟩,ht⟩
  have he : StaticInterior.val ∘ f=ᶠ[𝓝 z.1] g := by
    filter_upwards [hmap] with t ht
    exact C.interiorCurve_val p₀ (z:=(t,z.2)) ht.1 ht.2
  have hC := (C.point_curve_interior_C1 hz ht).congr_of_eventuallyEq he
  have hf := StaticInterior.contMDiffAt_of_val (by simp : (1:ℕ∞ω)≤∞) hC
  have hfD := hf.mdifferentiableAt (by simp : (1:ℕ∞ω)≠0)
  have hd : mfderiv 𝓘(ℝ,ℝ) I₀ f z.1 (1:ℝ)=StaticInterior.field Y (f z.1) := by
    apply (StaticInterior.val_deriv_bijective (f z.1)).1
    rw [StaticInterior.field_push]
    have hE := congrArg (fun D=>D (1:ℝ))
      (mfderiv_comp z.1 ((StaticInterior.val_smooth (f z.1)).mdifferentiableAt (by simp)) hfD)
    have h' : mfderiv 𝓘(ℝ,ℝ) I3 (StaticInterior.val ∘ f) z.1 (1:ℝ)=Y (StaticInterior.val (f z.1)) := by
      rw [he.mfderiv_eq]
      rw [C.interiorCurve_val p₀ (z:=z) hz ht]
      exact C.point_curve_interior_velocity hz ht
    exact hE.symm.trans h'
  have hDf : mfderiv 𝓘(ℝ,ℝ) I₀ f z.1 =
      (1:ℝ→L[ℝ]ℝ).smulRight (StaticInterior.field Y (f z.1)) := by
    apply ContinuousLinearMap.ext_ring
    change mfderiv 𝓘(ℝ,ℝ) I₀ f z.1 (1:ℝ)=
      (1:ℝ) • StaticInterior.field Y (f z.1)
    rw [one_smul]
    exact hd
  exact hDf ▸ hfD.hasMFDerivAt

end NativeBoundaryCollar

namespace StaticEigenlineCover
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
variable (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
local notation "C" => StaticEigenlineCover S hgap

def inwardLine (s : Bool) : PseudoRiemannianMetric.TangentField I3 C :=
  if s then conformalLine S hgap else -conformalLine S hgap

theorem inwardLine_smooth (s : Bool) : ContMDiff I3 I3.tangent ∞ (T% (inwardLine S hgap s)) := by
  cases s
  · exact (conformalLine_smooth S hgap).neg_section
  · exact conformalLine_smooth S hgap

theorem exists_cover_boundary_collar (z : C) (hz : z∈I3.boundary C) :
    ∃ s : Bool, z=boundarySection S hgap s (proj S hgap z) ∧
      Nonempty (NativeBoundaryCollar z (inwardLine S hgap s)) := by
  rcases boundarySection_exhaustive S hgap z hz with hs|hs
  all_goals
    first
    | refine ⟨true,hs,?_⟩
    | refine ⟨false,hs,?_⟩
  all_goals
    apply exists_nativeBoundaryCollar hz (conformalLapse S hgap)
      (conformalLapse_smooth S hgap) (conformalLapse_zero S hgap hz)
      (conformalLapse_nonneg S hgap) _ (inwardLine_smooth S hgap _)
    have hp : proj S hgap z∈I3.boundary M := by rw [cover_boundary_eq] at hz; exact hz
    have hb := boundaryMagnitude_pos S hp
    have hh := conformalLapse_boundary_rate S hgap z hz _ hs
    simp [inwardLine] at hh ⊢
    linarith

end StaticEigenlineCover
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity

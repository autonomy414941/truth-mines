module

public import TruthMines.Core.Geometry.Hodge.ChernWeil.ChernConnectionPresentation
public import TruthMines.Core.Geometry.Hodge.ChernWeil.ChernTraceLocal
public import TruthMines.Core.Geometry.Hodge.ChernWeil.HolomorphicBundleCharts
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Descent of the first Chern trace transgression

The difference between the Chern and the Grassmann trace coefficients
is an actual global smooth one-form. Both frame changes and changes of
base coordinates use the original holomorphic bundle and manifold atlases.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.Hodge.WeightedBundleCharts

open Bundle Filter IsManifold Set
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {V : M → Type*} [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℝ (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E)] [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℂ,E)]

local notation "Charts" => WeightedBundleCharts (E := E) (κ := κ) V
local notation "Frame" => Trivialization (κ → ℂ) (π (κ → ℂ) V)

section ChartLocal

variable (c : WeightedBundleCharts (E := E) (κ := κ) V ι) (e : Trivialization (κ → ℂ) (π (κ → ℂ) V)) [MemTrivializationAtlas e] (z : M)

/-- The Hermitian Gram matrix in a holomorphic frame and a base chart. -/
def chartGram : E → Matrix κ κ ℂ :=
  fun y => (c.frameInclusion e ((chartAt E z).symm y))ᴴ *
    c.frameInclusion e ((chartAt E z).symm y)

/-- The local trace transgression in an actual frame and base chart. -/
def chartTraceDifference : E → E →L[ℝ] ℂ :=
  connectionTraceDifference (c.frameInclusion e ∘ (chartAt E z).symm)
    (c.frameRetraction e ∘ (chartAt E z).symm)
    (c.chartGram e z) (fun y => (c.chartGram e z y)⁻¹)

omit [IsManifold 𝓘(ℂ,E) ∞ M] [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℂ,E)] in
private theorem chartTraceDifference_smooth {y : E} (hy : y ∈ (chartAt E z).target)
    (hx : (chartAt E z).symm y ∈ e.baseSet) :
    ContDiffAt ℝ ∞ (c.chartTraceDifference e z) y := by
  have hU := c.contDiffAt_chartFrameInclusion e hy hx
  have hV := c.contDiffAt_chartFrameRetraction e hy hx
  have hH := contDiffAt_gram hU
  have hHi := contDiffAt_gram_inverse hU _ (c.frameRetraction_mul_frameInclusion e hx)
  exact contDiffAt_connectionTraceDifference hU hV hH hHi

end ChartLocal

section FrameChange

variable (e e' : Trivialization (κ → ℂ) (π (κ → ℂ) V)) [MemTrivializationAtlas e] [MemTrivializationAtlas e']

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E)] in
private theorem chartFrameChange_holomorphic {z : M} {y : E} (hy : y ∈ (chartAt E z).target)
    (hx : (chartAt E z).symm y ∈ e'.baseSet ∩ e.baseSet) :
    DifferentiableAt ℂ (frameChange e e' ∘ (chartAt E z).symm) y := by
  let F := κ → ℂ
  let L : (F →L[ℂ] F) →L[ℂ] Matrix κ κ ℂ :=
    ({ toFun := fun B => LinearMap.toMatrix' B.toLinearMap
       map_add' := fun A B => by
         change LinearMap.toMatrix' (A.toLinearMap + B.toLinearMap) = _
         exact map_add LinearMap.toMatrix' A.toLinearMap B.toLinearMap
       map_smul' := fun a B => by
         change LinearMap.toMatrix' (a • B.toLinearMap) = _
         exact map_smul LinearMap.toMatrix' a B.toLinearMap } : (F →L[ℂ] F) →ₗ[ℂ] Matrix κ κ ℂ
      ).toContinuousLinearMap
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ ((chartAt E z).symm : E → M) y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas z) hy
  have hT : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F →L[ℂ] F) ∞
      (fun x => (e'.coordChangeL ℂ e x : F →L[ℂ] F)) ((chartAt E z).symm y) :=
    contMDiffAt_coordChangeL hx.1 hx.2
  have h := (contMDiffAt_iff_contDiffAt.mp (hT.comp y hc)).differentiableAt (by simp)
  apply (L.differentiableAt.comp y h).congr_of_eventuallyEq
  filter_upwards [(chartAt E z).continuousAt_symm hy
    ((e'.open_baseSet.inter e.open_baseSet).mem_nhds hx)] with w hw
  exact frameChange_eq_coordChangeL e e' hw

omit [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℂ,E)] [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E)]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V] [DecidableEq ι]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem chartGram_frameChange (c : Charts ι) {z : M} {y : E}
    (hy : (chartAt E z).symm y ∈ e.baseSet) :
    c.chartGram e' z y =
      (frameChange e e' ((chartAt E z).symm y))ᴴ * c.chartGram e z y *
        frameChange e e' ((chartAt E z).symm y) := by
  dsimp only [chartGram]
  rw [c.frameInclusion_change e e' hy, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem inv_gram_frameChange {H G Gi : Matrix κ κ ℂ}
    (hH : IsUnit H) (hGGi : G * Gi = 1) (hi : Gi * G = 1) :
    (Gᴴ * H * G)⁻¹ = Gi * H⁻¹ * Giᴴ := by
  have hH' := Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det _).mp hH)
  have hback : Gᴴ * Giᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hi, Matrix.conjTranspose_one]
  apply Matrix.inv_eq_right_inv
  calc
    _ = Gᴴ * (H * (G * Gi) * H⁻¹) * Giᴴ := by noncomm_ring
    _ = 1 := by rw [hGGi, Matrix.mul_one, hH', Matrix.mul_one, hback]

/-- The trace correction takes the same value in two native bundle frames. -/
theorem chartTraceDifference_frameChange (c : Charts ι) {z : M} {y u : E}
    (hy : y ∈ (chartAt E z).target)
    (hx : (chartAt E z).symm y ∈ e.baseSet ∩ e'.baseSet) :
    c.chartTraceDifference e' z y u = c.chartTraceDifference e z y u := by
  let base := ((chartAt E z).symm : E → M)
  let U := c.frameInclusion e ∘ base
  let W := c.frameRetraction e ∘ base
  let H := c.chartGram e z
  let Hi := fun t => (H t)⁻¹
  let G := frameChange e e' ∘ base
  let Gi := frameChange e' e ∘ base
  have hU := c.contDiffAt_chartFrameInclusion e hy hx.1
  have hH : ContDiffAt ℝ ∞ H y := contDiffAt_gram hU
  have hVU : W y * U y = 1 := c.frameRetraction_mul_frameInclusion e hx.1
  have hu : IsUnit (H y) := gram_isUnit_of_leftInverse (U y) (W y) hVU
  have hHi : Hi y * H y = 1 := Matrix.nonsing_inv_mul (H y) ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hG : DifferentiableAt ℂ G y := chartFrameChange_holomorphic e e' hy ⟨hx.2,hx.1⟩
  have hGGi : G y * Gi y = 1 := frameChange_mul_reverse e e' hx
  have heq : ∀ᶠ t in 𝓝 y, base t ∈ e.baseSet ∩ e'.baseSet :=
    (chartAt E z).continuousAt_symm hy ((e.open_baseSet.inter e'.open_baseSet).mem_nhds hx)
  have hUeq : c.frameInclusion e' ∘ base =ᶠ[𝓝 y] fun t => U t * G t :=
    heq.mono fun _ ht => c.frameInclusion_change e e' ht.1
  have hVeq : c.frameRetraction e' ∘ base =ᶠ[𝓝 y] fun t => Gi t * W t :=
    heq.mono fun _ ht => c.frameRetraction_change e e' ht.1
  have hHeq : c.chartGram e' z =ᶠ[𝓝 y] fun t => (G t)ᴴ * H t * G t :=
    heq.mono fun _ ht => chartGram_frameChange e e' c ht.1
  have hHieq : (fun t => (c.chartGram e' z t)⁻¹) =ᶠ[𝓝 y] fun t => Gi t * Hi t * (Gi t)ᴴ := by
    refine heq.mono fun t ht => ?_
    have hv : W t * U t = 1 := c.frameRetraction_mul_frameInclusion e ht.1
    have hh : IsUnit (H t) := gram_isUnit_of_leftInverse (U t) (W t) hv
    change (c.chartGram e' z t)⁻¹ = _
    rw [chartGram_frameChange e e' c ht.1]
    exact inv_gram_frameChange hh (frameChange_mul_reverse e e' ht)
      (frameChange_mul_reverse e' e ⟨ht.2,ht.1⟩)
  exact (connectionTraceDifference_congr hUeq hVeq hHeq hHieq).trans
    (connectionTraceDifference_frameChange (hU.differentiableAt (by simp))
      (hH.differentiableAt (by simp)) hG hHi hGGi hVU)

end FrameChange

section BaseChange

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem chartTransition_holomorphic {x z : M} {y : E}
    (hy : y ∈ (chartTransition (E := E) x z).source) :
    DifferentiableAt ℂ (chartTransition (E := E) x z : E → E) y := by
  obtain ⟨hz, hx⟩ := chartTransition_source hy
  have h₁ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E x) ((chartAt E z).symm y) :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hx
  have h₂ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ ((chartAt E z).symm : E → M) y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas z) hz
  exact (contMDiffAt_iff_contDiffAt.mp (h₁.comp y h₂)).differentiableAt (by simp)

omit [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℂ,E)] in
/-- The trace correction pulls back under the actual holomorphic coordinate change. -/
theorem chartTraceDifference_baseChange (c : Charts ι) (e : Frame) [MemTrivializationAtlas e]
    {x z : M} {y u : E} (hy : y ∈ (chartTransition (E := E) x z).source)
    (hx : (chartAt E z).symm y ∈ e.baseSet) :
    c.chartTraceDifference e z y u =
      c.chartTraceDifference e x (chartTransition (E := E) x z y)
        (fderiv ℝ (chartTransition (E := E) x z : E → E) y u) := by
  let g : E → E := chartTransition (E := E) x z
  have heq : (chartAt E z).symm =ᶠ[𝓝 y] ((chartAt E x).symm : E → M) ∘ g := by
    filter_upwards [(chartTransition (E := E) x z).open_source.mem_nhds hy] with w hw
    exact ((chartAt E x).left_inv (chartTransition_source hw).2).symm
  have hyx : g y ∈ (chartAt E x).target :=
    (chartAt E x).map_source (chartTransition_source hy).2
  have hxy : (chartAt E z).symm y = (chartAt E x).symm (g y) := heq.eq_of_nhds
  have hxx : (chartAt E x).symm (g y) ∈ e.baseSet := hxy ▸ hx
  have hU := c.contDiffAt_chartFrameInclusion e hyx hxx
  have hH : ContDiffAt ℝ ∞ (c.chartGram e x) (g y) := contDiffAt_gram hU
  have hUeq : c.frameInclusion e ∘ (chartAt E z).symm =ᶠ[𝓝 y]
      (c.frameInclusion e ∘ (chartAt E x).symm) ∘ g :=
    heq.mono (fun _ he => congrArg (c.frameInclusion e) he)
  have hVeq : c.frameRetraction e ∘ (chartAt E z).symm =ᶠ[𝓝 y]
      (c.frameRetraction e ∘ (chartAt E x).symm) ∘ g :=
    heq.mono (fun _ he => congrArg (c.frameRetraction e) he)
  have hHeq : c.chartGram e z =ᶠ[𝓝 y] c.chartGram e x ∘ g := by
    refine heq.mono fun _ hw => ?_
    exact congrArg (fun p => (c.frameInclusion e p)ᴴ * c.frameInclusion e p) hw
  have hHieq : (fun t => (c.chartGram e z t)⁻¹) =ᶠ[𝓝 y] (fun t => (c.chartGram e x t)⁻¹) ∘ g :=
    hHeq.mono (fun _ hh => congrArg Inv.inv hh)
  exact (connectionTraceDifference_congr hUeq hVeq hHeq hHieq).trans
    (connectionTraceDifference_comp (chartTransition_holomorphic hy)
      (hU.differentiableAt (by simp)) (hH.differentiableAt (by simp)))

end BaseChange

section Global

/-- The native conversion from a degree-one continuous covector to an alternating form. -/
def oneCovector :
    (E →L[ℝ] ℂ) ≃ₗᵢ[ℝ] (E [⋀^Fin 1]→L[ℝ] ℂ) :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)

/-- The trace correction field, defined using the native choices at each point. -/
def traceDifferenceField (c : Charts ι) : FormField E M 1 := fun x => by
  change E [⋀^Fin 1]→L[ℝ] ℂ
  exact oneCovector (c.chartTraceDifference (trivializationAt (κ → ℂ) V x) x (chartAt E x x))

private theorem chartForm_traceDifferenceField (c : Charts ι)
    (e : Frame) [MemTrivializationAtlas e] {z : M} {y : E}
    (hy : y ∈ (chartAt E z).target) (he : (chartAt E z).symm y ∈ e.baseSet) :
    chartForm (c.traceDifferenceField) z y = oneCovector (c.chartTraceDifference e z y) := by
  let x := (chartAt E z).symm y
  let ex := trivializationAt (κ → ℂ) V x
  let _ : MemTrivializationAtlas ex := inferInstanceAs (MemTrivializationAtlas (trivializationAt (κ → ℂ) V x))
  have hx : x ∈ (chartAt E x).source := mem_chart_source E x
  have htr : y ∈ (chartTransition (E := E) x z).source :=
    ⟨hy, hx⟩
  have hcenter : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x : M → E) x = ContinuousLinearMap.id ℝ E :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ,E)) (x := x)
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ((chartAt E z).symm : E → M) y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas z) hy
  have ho : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x : M → E) x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hx
  have hd : fderiv ℝ (chartTransition (E := E) x z : E → E) y =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) ((chartAt E z).symm : E → M) y := by
    have hh := mfderiv_comp y (ho.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartTransition (E := E) x z : E → E) y =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x : M → E) x).comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) ((chartAt E z).symm : E → M) y) at hh
    rw [hcenter] at hh
    erw [ContinuousLinearMap.id_comp] at hh
    exact (mfderiv_eq_fderiv (f := (chartTransition (E := E) x z : E → E)) (x := y)).symm.trans hh
  have hb : x ∈ ex.baseSet := mem_baseSet_trivializationAt (κ → ℂ) V x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [chartForm_apply]
  change c.chartTraceDifference ex x (chartAt E x x)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) ((chartAt E z).symm : E → M) y (v 0)) =
    c.chartTraceDifference e z y (v 0)
  rw [← hd]
  exact (c.chartTraceDifference_baseChange ex htr hb).symm.trans
    (c.chartTraceDifference_frameChange e ex hy ⟨he,hb⟩)

/-- The actual global trace correction, with smoothness witnessed in every
native base chart. -/
def globalChernTraceDifference (c : Charts ι) : SmoothForm E M 1 :=
  ⟨c.traceDifferenceField, fun z y hy => by
    let x := (chartAt E z).symm y
    let e := trivializationAt (κ → ℂ) V x
    let _ : MemTrivializationAtlas e :=
      inferInstanceAs (MemTrivializationAtlas (trivializationAt (κ → ℂ) V x))
    have he : x ∈ e.baseSet := mem_baseSet_trivializationAt (κ → ℂ) V x
    have h : ContDiffAt ℝ ∞ (fun w => oneCovector (c.chartTraceDifference e z w)) y :=
      (oneCovector (E := E)).toContinuousLinearEquiv.contDiff.contDiffAt.comp y
        (c.chartTraceDifference_smooth e z hy he)
    refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(chartAt E z).open_target.mem_nhds hy,
      (chartAt E z).continuousAt_symm hy (e.open_baseSet.mem_nhds he)] with w hw hw'
    exact c.chartForm_traceDifferenceField e hw hw'⟩

theorem chartForm_globalChernTraceDifference (c : Charts ι)
    (e : Frame) [MemTrivializationAtlas e] {z : M} {y : E}
    (hy : y ∈ (chartAt E z).target) (he : (chartAt E z).symm y ∈ e.baseSet) :
    chartForm (c.globalChernTraceDifference).field z y = oneCovector (c.chartTraceDifference e z y) :=
  c.chartForm_traceDifferenceField e hy he

end Global

end
end TruthMines.Core.Geometry.Hodge.WeightedBundleCharts

module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Initial
public import TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.FundamentalTheorem
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The actual tangent-bundle chart and derivative

The model of the tangent bundle of a real self-modeled manifold is
canonically the model vector space product. The Mathlib tangent-bundle
charts are preserved, not replaced by an arbitrary second charted
structure. For the tangent lift of a geodesic the chart derivative is
the existing second-order connection spray.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M

/-- The ordinary vector-space model uses the original Mathlib
tangent-bundle charted structure, through the product type tag. -/
abbrev tangentProductCharts : ChartedSpace (E × E) TM :=
  inferInstanceAs (ChartedSpace (ModelProd E E) TM)

attribute [local instance] tangentProductCharts

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Mathlib's tangent product model with corners is the canonical
self-model of the real product vector space. -/
theorem tangentProductManifold : IsManifold I₁ ∞ TM := by
  rw [modelWithCornersSelf_prod]
  exact inferInstanceAs (IsManifold (𝓘(ℝ,E)).tangent ∞ TM)

attribute [local instance] tangentProductManifold

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The Mathlib preferred chart on the actual tangent bundle records
the base chart and its actual derivative applied to the fiber vector. -/
theorem tangent_chart_formula (u v : TM)
    (h : v.1 ∈ (chartAt E u.1).source) :
    chartAt (E × E) u v =
      (chartAt E u.1 v.1, mvfderiv I₀ (chartAt E u.1) v.1 v.2) := by
  have eq := tangentMap_chart (I := I₀) (p := u) (q := v) h
  have eq' := congrArg (TotalSpace.toProd E E) eq
  exact eq'.symm

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem tangent_chart_source (u v : TM) :
    v ∈ (chartAt (E × E) u).source ↔ v.1 ∈ (chartAt E u.1).source :=
  TangentBundle.mem_chart_source_iff v u

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem tangent_chart_target (u : TM) (z : E × E) :
    z ∈ (chartAt (E × E) u).target ↔ z.1 ∈ (chartAt E u.1).target :=
  TangentBundle.mem_chart_target_iff z u

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The genuine tangent bundle of a Hausdorff manifold is Hausdorff.
Distinct base events are separated by projection; distinct vectors
over the same event are separated by one common tangent chart. -/
theorem tangentProductT2 [T2Space M] : T2Space TM := by
  refine ⟨?_⟩
  intro u v uv
  by_cases same : u.1 = v.1
  · let c := chartAt (E × E) u
    have hu : u ∈ c.source := mem_chart_source (E × E) u
    have hv : v ∈ c.source :=
      (tangent_chart_source u v).2 (same ▸ mem_chart_source E u.1)
    have ne : c u ≠ c v := fun e => uv (c.injOn hu hv e)
    obtain ⟨U,V,oU,oV,hU,hV,disj⟩ := t2_separation ne
    refine ⟨c.source ∩ c ⁻¹' U,c.source ∩ c ⁻¹' V,
      c.isOpen_inter_preimage oU,c.isOpen_inter_preimage oV,⟨hu,hU⟩,⟨hv,hV⟩,?_⟩
    exact Set.disjoint_left.2 (fun w hw h => Set.disjoint_left.1 disj hw.2 h.2)
  · obtain ⟨U,V,oU,oV,hU,hV,disj⟩ := t2_separation same
    let proj : TM → M := fun w => w.1
    have hp : Continuous proj := FiberBundle.continuous_proj E (TangentSpace I₀ : M → Type _)
    refine ⟨proj ⁻¹' U,proj ⁻¹' V,oU.preimage hp,oV.preimage hp,hU,hV,?_⟩
    exact Set.disjoint_left.2 (fun w hw h => Set.disjoint_left.1 disj hw h)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- An actual smooth curve has an actual smooth native tangent lift. -/
theorem tangentLift_smoothAt {γ : ℝ → M} {t : ℝ}
    (h : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t) :
    ContMDiffAt 𝓘(ℝ,ℝ) I₁ ∞ (tangentLift (E := E) γ) t := by
  let f : ℝ → TangentBundle 𝓘(ℝ,ℝ) ℝ := fun s => TotalSpace.mk' ℝ s (1:ℝ)
  have hf : ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ)).tangent ∞ f := by
    intro s
    exact contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const
  have hg : ContMDiffAt (𝓘(ℝ,ℝ)).tangent (𝓘(ℝ,E)).tangent ∞
      (tangentMap 𝓘(ℝ,ℝ) I₀ γ) (f t) := h.contMDiffAt_tangentMap (by simp)
  have lift : ContMDiffAt 𝓘(ℝ,ℝ) (𝓘(ℝ,E)).tangent ∞ (tangentLift (E := E) γ) t :=
    hg.comp t hf.contMDiffAt
  rw [modelWithCornersSelf_prod]
  exact lift

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem tangent_proj_smooth :
    ContMDiff I₁ I₀ ∞ (fun u : TM => u.1) := by
  rw [modelWithCornersSelf_prod]
  exact Bundle.contMDiff_proj (TangentSpace I₀ : M → Type _)

variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))

/-- The coordinate vector field of the original connection in the
base chart associated with a preferred tangent-bundle chart. -/
def coordinateSpray (u : TM) (z : E × E) : E × E :=
  spray (fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ E)
    (chartAt E u.1) D ((chartAt E u.1).symm y)) z

/-- The derivative of the tangent lift in a genuine tangent-bundle
chart obeys the genuine chart spray equation. -/
theorem lift_chart_rate (u : TM) {γ : ℝ → M} {J : Set ℝ} {t : ℝ}
    (geo : IsGeodesicOn D γ J) (oJ : IsOpen J) (ht : t ∈ J)
    (hp : γ t ∈ (chartAt E u.1).source) :
    HasDerivAt (fun s => chartAt (E × E) u (tangentLift γ s))
      (coordinateSpray D u (chartAt (E × E) u (tangentLift γ t))) t := by
  let c := chartAt E u.1
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas u.1
  have hs := geo.1.contMDiffAt (oJ.mem_nhds ht)
  have hpos : HasDerivAt (fun s => c (γ s)) (chartVelocity c γ t) t :=
    chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hp) hs
  have hv := geo.2 c hc t ht hp
  rw [←AtlasChart.connectionSymbol_apply (Module.finBasis ℝ E) c hc D hp] at hv
  have eq : (fun s => chartAt (E × E) u (tangentLift γ s)) =ᶠ[𝓝 t]
      fun s => (c (γ s),chartVelocity c γ s) := by
    filter_upwards [hs.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with s h
    exact tangent_chart_formula u (tangentLift γ s) h
  have rate := HasDerivAt.congr_of_eventuallyEq (HasDerivAt.prodMk hpos hv) eq
  rw [tangent_chart_formula u (tangentLift γ t) hp, coordinateSpray]
  change HasDerivAt _ (chartVelocity c γ t,
    -AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm (c (γ t)))
      (chartVelocity c γ t) (chartVelocity c γ t)) t
  rw [c.left_inv hp]
  exact rate

end TruthMines.Core.Geometry.Lorentzian.GeodesicFlow

module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.TangentCharts

/-! # The smooth canonical geodesic spray on the true tangent bundle

Use each preferred tangent chart to define the actual vector at its
center. An actual affine geodesic with the prescribed initial vector
shows that the derivative of its tangent lift gives the same vector
in every chart containing the event. Hence these formulas glue
without any choice of a parallel transport or a coordinate proxy.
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
attribute [local instance] tangentProductCharts tangentProductManifold
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)

/-- The single canonical affine geodesic spray, a genuine tangent
vector at each vector of the original tangent bundle. -/
def nativeSpray (u : TM) : TangentSpace I₁ u :=
  (mfderiv I₁ I₁ (chartAt (E × E) u) u).inverse
    (coordinateSpray D u (chartAt (E × E) u u))

omit [CompleteSpace E] in
/-- In the preferred tangent chart the spray has its standard
coordinate formula. -/
theorem nativeSpray_self_chart (u : TM) :
    mfderiv I₁ I₁ (chartAt (E × E) u) u (nativeSpray D u) =
      coordinateSpray D u (chartAt (E × E) u u) := by
  exact (AtlasChart.deriv_invertible (chartAt (E × E) u)
    (IsManifold.chart_mem_maximalAtlas u) (mem_chart_source (E × E) u)).self_apply_inverse _

/-- Every genuine affine geodesic differentiates on the actual
tangent bundle to the canonical spray. -/
theorem tangentLift_velocity {γ : ℝ → M} {J : Set ℝ} {t : ℝ}
    (geo : IsGeodesicOn D γ J) (oJ : IsOpen J) (ht : t ∈ J) :
    (curveVelocity (I := I₁) (tangentLift (E := E) γ) t : E × E) =
      nativeSpray D (tangentLift (E := E) γ t) := by
  let u := tangentLift (E := E) γ t
  let c := chartAt (E × E) u
  have hc : c ∈ IsManifold.maximalAtlas I₁ ∞ TM := IsManifold.chart_mem_maximalAtlas u
  have hu : u ∈ c.source := mem_chart_source (E × E) u
  have hbase : γ t ∈ (chartAt E u.1).source := mem_chart_source E (γ t)
  have hv := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hu)
    (tangentLift_smoothAt (geo.1.contMDiffAt (oJ.mem_nhds ht)))
  have eq := hv.unique (lift_chart_rate D u geo oJ ht hbase)
  apply (AtlasChart.deriv_invertible c hc hu).injective
  change mfderiv I₁ I₁ c u (curveVelocity (I := I₁) (tangentLift (E := E) γ) t) =
    mfderiv I₁ I₁ c u (nativeSpray D u)
  rw [show mfderiv I₁ I₁ c u (nativeSpray D u) = coordinateSpray D u (c u) from
    nativeSpray_self_chart D u]
  exact eq

include hreg

/-- The native spray has the same formula in every preferred tangent
chart on its whole actual source, proved by a common geodesic lift. -/
theorem nativeSpray_chart (u v : TM) (h : v ∈ (chartAt (E × E) u).source) :
    mfderiv I₁ I₁ (chartAt (E × E) u) v (nativeSpray D v) =
      coordinateSpray D u (chartAt (E × E) u v) := by
  obtain ⟨r,rp,γ,geo,init⟩ := exists_initial_geodesic D hreg v
  have hz : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith,rp⟩
  let c := chartAt (E × E) u
  have hc : c ∈ IsManifold.maximalAtlas I₁ ∞ TM := IsManifold.chart_mem_maximalAtlas u
  have hp : tangentLift (E := E) γ 0 ∈ c.source := by rwa [init]
  have hb := (tangent_chart_source u (tangentLift (E := E) γ 0)).1 hp
  have hs := tangentLift_smoothAt (geo.1.contMDiffAt (isOpen_Ioo.mem_nhds hz))
  have hd := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hp) hs
  have rate := hd.unique (lift_chart_rate D u geo isOpen_Ioo hz hb)
  change mfderiv I₁ I₁ c (tangentLift (E := E) γ 0) (curveVelocity (I := I₁) (tangentLift (E := E) γ) 0) =
      coordinateSpray D u (c (tangentLift (E := E) γ 0)) at rate
  rw [tangentLift_velocity D geo isOpen_Ioo hz,init] at rate
  exact rate

/-- Smoothness is actual smoothness of the double-tangent-bundle
section. It follows locally by pulling back the smooth chart spray
through a genuine tangent-bundle chart. -/
theorem nativeSpray_smooth :
    ContMDiff I₁ (𝓘(ℝ,E × E)).tangent ∞
      (fun u : TM => TotalSpace.mk' (E × E) u (nativeSpray D u)) := by
  intro u
  let c := chartAt (E × E) u
  have hc : c ∈ IsManifold.maximalAtlas I₁ ∞ TM := IsManifold.chart_mem_maximalAtlas u
  have hu : u ∈ c.source := mem_chart_source (E × E) u
  let d := chartAt E u.1
  have hd : d ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas u.1
  have hdom : c u ∈ d.target ×ˢ (univ : Set E) :=
    ⟨(tangent_chart_target u (c u)).1 (c.map_source hu),trivial⟩
  have sm : ContDiffOn ℝ ∞ (coordinateSpray D u) (d.target ×ˢ (univ : Set E)) :=
    chartSpray_smooth (Module.finBasis ℝ E) d hd D hreg
  have smAt := sm.contDiffAt ((d.open_target.prod isOpen_univ).mem_nhds hdom)
  have pull := (contMDiffAt_vectorSpace_iff_contDiffAt.2 smAt).mpullback_vectorField_preimage
    (contMDiffAt_of_mem_maximalAtlas hc hu) (AtlasChart.deriv_invertible c hc hu) (by simp)
  apply pull.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hu] with v hv
  have hi := AtlasChart.deriv_invertible c hc hv
  have eq : nativeSpray D v = VectorField.mpullback I₁ I₁ c (coordinateSpray D u) v := by
    apply hi.injective
    rw [show mfderiv I₁ I₁ c v (nativeSpray D v) = coordinateSpray D u (c v) from
      nativeSpray_chart D hreg u v hv]
    exact (hi.self_apply_inverse _).symm
  rw [eq]

end TruthMines.Core.Geometry.Lorentzian.GeodesicFlow

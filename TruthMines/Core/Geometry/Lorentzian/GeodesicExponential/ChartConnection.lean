module

public import TruthMines.Core.Geometry.Lorentzian.ChartCurvature
public import TruthMines.Core.Geometry.Lorentzian.KillingTransport.CoordinateJet

/-! # The actual smooth coordinate connection symbol on the chart target -/
@[expose] public noncomputable section
open Filter Set Bundle FiberBundle
open scoped ContDiff Topology Manifold
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open CurvatureOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

private def assemble {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (ι → V) →ₗ[ℝ] E →L[ℝ] V :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℝ).toLinearMap

/-- The projected geometric symbol, already defined by the curvature
chart bridge, is smooth jointly in the chart target coordinate. -/
theorem connectionSymbol_smooth (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) :
    ContDiffOn ℝ ∞ (fun y => AtlasChart.connectionSymbol b c D (c.symm y)) c.target := by
  let A : (ι → E) →L[ℝ] (E →L[ℝ] E) := (assemble b).toContinuousLinearMap
  let B : (ι → (E →L[ℝ] E)) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
    (assemble b).toContinuousLinearMap
  let S (j : ι) := AtlasChart.field c (b j)
  let C (j i : ι) (y : E) := AtlasConnection.coordinateVelocity c (along D (S i) (S j)) (c.symm y)
  have hS (j : ι) : CMDiff[c.source] ∞ (T% (S j)) :=
    fun _ hq => (AtlasChart.field_smooth c hc (b j) hq).contMDiffWithinAt
  have hC (j i : ι) : ContDiffOn ℝ ∞ (C j i) c.target := by
    intro y hy
    have hp := c.map_target hy
    have hY := (KillingTransport.along_smooth c D hreg _ _ (hS i) (hS j)).contMDiffAt
      (c.open_source.mem_nhds hp)
    have h := AtlasConnection.coordinateVelocity_smooth c hc hp (along D (S i) (S j)) hY
    exact (h.comp y (contMDiffAt_symm_of_mem_maximalAtlas hc hy)).contDiffAt.contDiffWithinAt
  have hA (j : ι) : ContDiffOn ℝ ∞ (fun y => A (fun i => C j i y)) c.target :=
    A.contDiff.comp_contDiffOn (contDiffOn_pi.mpr (hC j))
  have hB : ContDiffOn ℝ ∞ (fun y => B (fun j => A (fun i => C j i y))) c.target :=
    B.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hA)
  exact hB

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential

module

public import TruthMines.Core.Geometry.Lorentzian.ChartCurvature
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.SprayFlow
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Smoothness of the actual connection spray in an atlas chart

Evaluation on chart fields establishes smoothness of the full connection symbol;
no auxiliary connection or separate regularity assumption about the
operator-valued symbol is required.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set Bundle FiberBundle
open scoped ContDiff Topology Manifold
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open CurvatureOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- A smooth connection has smooth full bilinear symbols in every chart,
as follows by evaluating the existing symbol on constant chart fields. -/
theorem chartSymbol_smooth (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) :
    ContDiffOn ℝ ∞ (fun y => AtlasChart.connectionSymbol b c D (c.symm y))
      c.target := by
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  intro y hy
  have hp := c.map_target hy
  have hS (a : E) : ContMDiffOn I₀ (𝓘(ℝ,E)).tangent ∞
      (fun q => TotalSpace.mk' E q (AtlasChart.field c a q)) c.source :=
    fun q hq => (AtlasChart.field_smooth c hc a hq).contMDiffWithinAt
  have hY := (((hreg c.source c.open_source).contMDiff
    (σ := AtlasChart.field c u) (hS u)).clm_bundle_apply
      (hS v)).contMDiffAt (c.open_source.mem_nhds hp)
  have h := AtlasConnection.coordinateVelocity_smooth c hc hp
    (CurvatureOperator.along D (AtlasChart.field c v) (AtlasChart.field c u)) hY
  apply (h.comp y (contMDiffAt_symm_of_mem_maximalAtlas hc hy)).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact AtlasChart.connectionSymbol_apply b c hc D (c.map_target hx) u v
  · exact AtlasChart.connectionSymbol_apply b c hc D hp u v

/-- The genuine smooth affine connection induces a smooth spray on
the entire chart tangent domain. -/
theorem chartSpray_smooth (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) :
    ContDiffOn ℝ ∞ (spray (fun y => AtlasChart.connectionSymbol b c D (c.symm y)))
      (c.target ×ˢ (univ : Set E)) := by
  let Γ := fun y => AtlasChart.connectionSymbol b c D (c.symm y)
  have hΓ : ContDiffOn ℝ ∞ (fun q : E × E => Γ q.1) (c.target ×ˢ (univ : Set E)) :=
    (chartSymbol_smooth b c hc D hreg).comp contDiff_fst.contDiffOn (fun _ h => h.1)
  exact contDiff_snd.contDiffOn.prodMk
    ((hΓ.clm_apply contDiff_snd.contDiffOn).clm_apply contDiff_snd.contDiffOn).neg

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential

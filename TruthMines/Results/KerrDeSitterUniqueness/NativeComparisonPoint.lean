module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCircularEinstein
public import TruthMines.Results.KerrDeSitterUniqueness.ComparisonFields
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.Statement.CircularGeometry
import Mathlib.Tactic

/-! # Native comparison chart for the frozen spacetime

The comparison curvature estimates are applied to the realized
manifold metric and its actual Levi-Civita connection. All four
Ricci components have already been matched to the frozen metric. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterAreaMetricEstimates
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeCircular
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)

theorem Q_comparison (S:Space):
    Q S=conformalBase S.μ S.a:=by
  funext p
  unfold Q conformalBase
  rw [mul_comm (Real.exp (2*S.a p)) (S.μ^2)]

theorem G_comparison (S:Space):
    G S=lapseAxialGram S.U S.V S.drag:=rfl

theorem native_comparison_points (S:Space):
    ∃D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:exterior→Type _),
      ∀q∈Exterior,∃p:exterior,proj (chart p)=q∧Nonempty
        (CircularEinsteinPoint (metric S) D chart p (conformalBase S.μ S.a)
          S.U S.V S.drag Exterior S.Λ):=by
  obtain ⟨D,hc,ht⟩:=AtlasConnection.existsCompatibleTorsionFree (metric S)
  refine ⟨D,?_⟩
  intro q hq
  let p:=point q hq
  have ep:proj (chart p)=q:=point_proj q hq
  have H:proj (chart p)∈Exterior:=by rwa [ep]
  have reg:RegularBlocks (conformalBase S.μ S.a)
      (lapseAxialGram S.U S.V S.drag) Exterior:=by
    rw [←Q_comparison,←G_comparison]
    exact regularBlocks S
  refine ⟨p,ep,⟨⟨hc,ht,(metric S).compatible_torsionFree_smooth D hc ht,
    chart_atlas,reg,((U_smooth S).of_le (by simp)).contDiffOn,
    ((V_smooth S).of_le (by simp)).contDiffOn,
    (S.drag_smooth.differentiable (by simp)).differentiableOn,
    (fun y hy=>⟨(U_pos S hy).ne',(V_pos S hy).ne'⟩),
    chart_source p,H,?_,?_,?_⟩⟩⟩
  · rw [←Q_comparison,←G_comparison]
    exact metric_represents S p
  · rw [←Q_comparison,←G_comparison]
    exact orbit_symbol_diff S H
  · exact manifold_ricci_einstein S D hc ht p

end TruthMines.Results.KerrDeSitterUniqueness.NativeCircular

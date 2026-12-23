module

public import TruthMines.Core.Geometry.Lorentzian.CurvatureTensor
public import TruthMines.Core.Geometry.Lorentzian.MetricConnection

/-!
# Intrinsic vacuum on a smooth Lorentzian manifold

The definition concerns the Ricci tensor of an actual smooth metric-compatible,
torsion-free tangent connection. It uses no ambient coordinates, boundaryless
Euclidean open model, selected observer, or external existence axiom.
-/

@[expose] public section
set_option autoImplicit false
open Set Bundle
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.LorentzianMetric
open CurvatureOperator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth Lorentzian metric is vacuum (zero cosmological constant) if its
actual Levi-Civita connection has zero bilinear Ricci tensor in every fibre. Its
regularity on every open set includes global smoothness by taking the whole manifold. -/
def IsVacuum (g : LorentzianMetric I M) : Prop :=
  ∃ D : CovariantDerivative I E (TangentSpace I : M → Type _),
    g.toPseudoRiemannianMetric.Compatible D ∧ ∃ ht : D.torsion = 0,
      ∃ hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U,
        ∀ p : M, ricciTensor D hs ht p = 0

end TruthMines.Core.Geometry.Lorentzian.LorentzianMetric

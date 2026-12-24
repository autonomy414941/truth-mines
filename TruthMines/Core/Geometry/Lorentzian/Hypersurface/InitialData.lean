module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.MetricContractions

/-! # Intrinsically constrained vacuum initial data

The initial Riemannian metric and symmetric second form live on the
actual initial manifold, not in a pre-existing spacetime. Both Einstein
constraints are expressed using the true intrinsic curvature, induced
connection, scalar trace and its manifold differential. Orthogonal
frames are genuine finite tangent bases, and their existence follows
from positivity of the metric.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian
variable {X S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Bilin" => (X →L[ℝ] X →L[ℝ] ℝ)
local notation "ConnS" => CovariantDerivative Iₛ X (TangentSpace Iₛ : S → Type _)

/-- The exact vacuum Hamiltonian and momentum constraints on a native
Riemannian metric and a symmetric covariant two-tensor. The connection
witness is the actual smooth metric-compatible torsion-free connection. -/
def PseudoRiemannianMetric.SatisfiesVacuumConstraints
    (g : PseudoRiemannianMetric Iₛ S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ) : Prop :=
  ∃ (C : ConnS) (ht : C.torsion = 0)
    (hs : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn X ∞ C.toFun U),
    g.Compatible C ∧
    ∀ (s : S) (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace Iₛ s))) ℝ (TangentSpace Iₛ s)),
      (∀ i j, g.form s (b i) (b j) = if i = j then 1 else 0) →
      ((∑ i, CurvatureOperator.ricciTensor C hs ht s (b i) (b i)) +
        (g.meanCurvature K s)^2 - ∑ i, ∑ j, (K s (b i) (b j))^2 = 0) ∧
      ∀ v : TangentSpace Iₛ s,
        (∑ i, SpacelikeMarking.covariantSecondFormAt C K s (b i) (b i) v) -
          mvfderiv Iₛ (g.meanCurvature K) s v = 0

/-- Smooth vacuum Einstein initial data in arbitrary finite spatial
dimension. No embedding, spacetime metric, or evolution is an input. -/
structure VacuumInitialData (X S : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [FiniteDimensional ℝ X] [TopologicalSpace S] [ChartedSpace X S]
    [IsManifold 𝓘(ℝ,X) ∞ S] where
  metric : PseudoRiemannianMetric 𝓘(ℝ,X) S
  positive : ∀ s : S, ∀ v : TangentSpace 𝓘(ℝ,X) s, v ≠ 0 → 0 < metric.form s v v
  second : ∀ s : S, TangentSpace 𝓘(ℝ,X) s →L[ℝ] TangentSpace 𝓘(ℝ,X) s →L[ℝ] ℝ
  second_smooth : ContMDiff 𝓘(ℝ,X) (ModelWithCorners.prod 𝓘(ℝ,X) 𝓘(ℝ,X →L[ℝ] X →L[ℝ] ℝ)) ∞
    (fun s => TotalSpace.mk' (X →L[ℝ] X →L[ℝ] ℝ) s (second s))
  second_symmetric : ∀ s u v, second s u v = second s v u
  constraints : metric.SatisfiesVacuumConstraints second

end TruthMines.Core.Geometry.Lorentzian

module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.GeometricTrace
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernConnectionGeometry

/-!
# The Chern connection of a holomorphic bundle

The existing weighted bundle charts yield the connection, the
integrability condition and the geometric semiregularity theorem.
The power traces of its curvature compute the same unnormalized
de Rham classes as the projector formula for the Chern character.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.WeightedBundleCharts

open Bundle SmoothFormMatrix Semiregularity Semiregularity.Forms
open scoped Manifold ContDiff TensorProduct

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {V : M → Type*} [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℝ (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E)] [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℂ,E)]
  (c : WeightedBundleCharts (E := E) (κ := κ) V ι)

/-- The Chern connection of a holomorphic bundle with the given atlas.
Integrability follows from the geometric (1,1) calculation. -/
def chernConnection : ProjectedConnection E M (ι × κ) where
  P := c.projector
  projection := c.isProjector
  correction := c.globalChernAmbientDifference
  left := c.globalChernAmbientDifference_supported.1
  right := c.globalChernAmbientDifference_supported.2
  integrable i j := InFiltration.of_type (c.projectedChernCurvature_type11 i j) (by decide) le_rfl

/-- The cocycle in the k-th component is the ordinary trace against
the k-th power of the existing geometric Chern curvature. -/
theorem chern_tracedPower_val (k : ℕ) (z : c.chernConnection.pair.lieQuotient.cycles 2) :
    (c.chernConnection.tracedPower k z).val =
      (ofHomogeneous c.projectedChernCurvature ^ k * z.val.val).trace :=
  c.chernConnection.tracedPower_val k z

/-- The unnormalized power trace is cohomologous to the native
projector form used for the degree-2k component of the Chern character. -/
theorem chern_trace_exact (k : ℕ) :
    ∃ b : SmoothExteriorRing E M,
      c.chernConnection.trace.tr (c.chernConnection.pair.F ^ k) -
        DirectSum.of (SmoothForm E M) (2*k) (projectorCurvatureForm c.projector k) =
          smoothExteriorDifferential b := by
  have he := geometricProjectedConnectionComparison c.projector c.globalChernAmbientDifference
    c.isProjector c.globalChernAmbientDifference_supported.1
    c.globalChernAmbientDifference_supported.2
  let P := ofHomogeneous c.projector
  let F := ofHomogeneous (smoothMatrixCurvature c.ambientChernConnection)
  have hi : P * P = P := ofHomogeneous_projector c.isProjector
  have hc : Commute P F := he.1
  have hv : c.chernConnection.pair.F.val = F * P :=
    c.chernConnection.curvature_eq.trans (ofHomogeneous_wedge _ _)
  have hp (n : ℕ) : (c.chernConnection.pair.F ^ n).val = P * F ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change c.chernConnection.pair.F.val * (c.chernConnection.pair.F ^ n).val = _
      rw [hv, ih, ← mul_assoc, mul_assoc F P P, hi, ← hc.eq, mul_assoc]
  change ∃ b : SmoothExteriorRing E M, Matrix.trace (c.chernConnection.pair.F ^ k).val - _ =
    smoothExteriorDifferential b
  rw [hp]
  exact he.2 k

variable {B : Type*} [CommRing B] [Algebra ℂ B]

/-- The semiregularity maps of the actual Chern connection kill every
small-extension obstruction to its Maurer–Cartan lifting problem. -/
theorem chern_semiregularity {m J : Ideal B} {x : B ⊗[ℂ] c.chernConnection.summand.End}
    (h : c.chernConnection.pair.Lift m J x) (k : ℕ) :
    (c.chernConnection.sigma k).lTensor (J.restrictScalars ℂ) h.obstructionTensor = 0 :=
  c.chernConnection.sigma_obstruction h k

end TruthMines.Core.AlgebraicGeometry.Hodge.WeightedBundleCharts

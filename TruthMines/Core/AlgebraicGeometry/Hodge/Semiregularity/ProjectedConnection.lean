module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Filtration
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ProjectorConnectionPath

/-!
# Endomorphism-valued forms of a bundle presented by a smooth projector

This realizes Example 2.3 of Bandiera–Lepri–Manetti. All operations
are on the existing smooth differential forms of a complex manifold.
An integrable (0,1) connection means that the projected curvature
has no (0,2) part. A Chern connection supplies this condition.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity

open SmoothFormMatrix CurvedAlgebra Forms
open scoped Manifold ContDiff

/-- A connection on the image of a smooth idempotent, expressed as a
supported change of its Grassmann connection, with integrable (0,1) part. -/
structure ProjectedConnection (E M ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [Fintype ι] where
  P : Matrix ι ι (SmoothForm E M 0)
  projection : wedge P P = P
  correction : Matrix ι ι (SmoothForm E M 1)
  left : wedge P correction = correction
  right : wedge correction P = correction
  integrable : ∀ i j, InFiltration 1
    (wedge (smoothMatrixCurvature (ambientGrassmannConnection P + correction)) P i j)

namespace ProjectedConnection

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [Fintype ι] [DecidableEq ι]
  (c : ProjectedConnection E M ι)

local notation "Ω" => SmoothExteriorRing E M
local notation "A" => CurvedAlgebra.matrices ι (deRham E M)

/-- The ambient connection form. -/
def form : Matrix ι ι (SmoothForm E M 1) := ambientGrassmannConnection c.P + c.correction

/-- The projected curvature form. -/
def curvature : Matrix ι ι (SmoothForm E M 2) := wedge (smoothMatrixCurvature c.form) c.P

omit [DecidableEq ι] in
theorem oneForm : ofHomogeneous c.form ∈ (deRham E M).matrixDegree ι 1 :=
  fun i j => by rw [ofHomogeneous_apply]; exact of_mem (c.form i j)

theorem zeroForm : ofHomogeneous c.P ∈ (A).degree 0 :=
  fun i j => by rw [ofHomogeneous_apply]; exact of_mem (c.P i j)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem diff_matrix (X : Matrix ι ι Ω) :
    (A).D X = X.map smoothExteriorDifferentialLinear := by
  ext1 i j
  exact (smoothExteriorDifferentialLinear_apply (X i j)).symm

theorem parallel : (A).covariant (ofHomogeneous c.form) (ofHomogeneous c.P) = 0 := by
  have hd : (A).D (ofHomogeneous c.P) = ofHomogeneous (exteriorDerivative c.P) :=
    (diff_matrix _).trans (map_smoothExteriorDifferentialLinear_ofHomogeneous c.P)
  have hp : ofHomogeneous (exteriorDerivative c.P) =
      ofHomogeneous c.P * ofHomogeneous c.form - ofHomogeneous c.form * ofHomogeneous c.P :=
    smoothProjector_parallel c.P c.correction c.projection c.left c.right
  have hs : (A).s (ofHomogeneous c.P) = ofHomogeneous c.P := by
    simpa using (A).parity _ _ c.zeroForm
  rw [covariant_apply, hd, hp, hs, sub_add_cancel, sub_self]

/-- The same projector inside the connected matrix algebra. -/
def summand : ((A).connect c.oneForm).Parallel where
  e := ofHomogeneous c.P
  idem := ofHomogeneous_projector c.projection
  constant := c.zeroForm
  parallel := c.parallel

/-- The abstract curvature on the corner agrees with the geometric
curvature, with no extra term from the complementary summand. -/
theorem curvature_eq : c.summand.F.val = ofHomogeneous c.curvature := by
  have hf : (A).F = 0 := map_zero (Matrix.scalar ι : Ω →+* Matrix ι ι Ω)
  change ((A).F + (A).D (ofHomogeneous c.form) + ofHomogeneous c.form * ofHomogeneous c.form) *
    ofHomogeneous c.P = ofHomogeneous (wedge (smoothMatrixCurvature c.form) c.P)
  rw [hf, zero_add, ofHomogeneous_wedge, exteriorCurvature, diff_matrix]
  rfl

variable [IsManifold 𝓘(ℂ, E) ∞ M]

theorem curvature_mem :
    c.summand.F.val ∈ ((filtration E M 1).sub.matrix : Submodule ℂ (Matrix ι ι Ω)) := by
  rw [c.curvature_eq]
  intro i j
  rw [ofHomogeneous_apply]
  exact FilteredSum.of_form (c.integrable i j)

/-- The actual corner of endomorphism-valued forms modulo forms of
positive holomorphic degree. -/
def pair : Pair ℂ c.summand.End :=
  endomorphisms (filtration E M 1) c.oneForm c.summand c.curvature_mem

/-- The ordinary matrix trace to smooth scalar forms. -/
def trace : c.pair.Trace Ω :=
  endomorphismTrace (filtration E M 1) c.oneForm c.summand gradedComm c.curvature_mem

end ProjectedConnection
end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity

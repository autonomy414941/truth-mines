module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.TensorHaar

/-!
# Link intertwiners for the spin-foam expansion

On each lattice link the outgoing matrix entries and conjugate incoming
entries form one unitary tensor representation. Integrating its coefficients
is exactly the orthogonal projection onto invariants, including when a link
appears several times in the same plaquette.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Matrix

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

variable {E V G : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  (a : E → IrrepClass G) (s t : E → V) (v : V) (μ : Measure G)
  [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]

/-- The invariant projector on the oriented tensor factors of one link. -/
theorem starProjection_eq_vertexTensorAverage (x : EuclideanSpace ℂ (VertexSlot a s t v)) :
    (vertexInvariantSpace a s t v).starProjection x = vertexTensorAverage a s t v μ x :=
  matrixRep_starProjection _ (continuous_vertexTensorRep a s t v) μ x

/-- A coefficient of the orthogonal intertwiner projector. No integration
is used in the definition. -/
def invariantProjectorEntry (i j : VertexSlot a s t v) : ℂ :=
  ((vertexInvariantSpace a s t v).starProjection
    (EuclideanSpace.basisFun (VertexSlot a s t v) ℂ j)) i

/-- Actual Haar integration of the full incidence tensor gives this entry. -/
theorem integral_vertexTensorMatrix [Measure.IsInvInvariant μ] (i j : VertexSlot a s t v) :
    (∫ g : G, vertexTensorMatrix a s t v g i j ∂μ) = invariantProjectorEntry a s t v i j := by
  classical
  rw [invariantProjectorEntry, starProjection_eq_vertexTensorAverage a s t v μ,
    vertexTensorAverage_apply]
  rw [← integral_inv_eq_self (f := fun g : G => vertexTensorMatrix a s t v g i j) μ]
  apply integral_congr_ae
  filter_upwards with g
  rw [vertexTensorRep_apply_pointwise]
  simp [EuclideanSpace.basisFun_apply]

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

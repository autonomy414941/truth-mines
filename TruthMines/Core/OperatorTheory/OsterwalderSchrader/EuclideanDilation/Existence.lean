module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Quantization
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Uniqueness

/-!
# The minimal Euclidean dilation theorem

Neeb and Ólafsson, Proposition 4.1. The Euclidean space is complete
in the same universe as the input. Uniqueness in arbitrary universes
is Realization.unique_equivalence.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation

open scoped NNReal Topology

universe u

/-- Every strongly continuous Hermitian contraction semigroup admits
a reflection-positive Euclidean realization with a cyclic time-zero
slice that maps unitarily onto the entire completed physical space. -/
theorem exists_realization {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {C : ℝ≥0 → H →L[ℂ] H} (h : HermitianFlow C) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E), Nonempty (Realization C E) := by
  let _ : Fact (HermitianFlow.kernel C).PosSemidef := ⟨h.kernel_positive⟩
  exact ⟨Ambient C, inferInstance, inferInstance, inferInstance, ⟨Ambient.realization h⟩⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation

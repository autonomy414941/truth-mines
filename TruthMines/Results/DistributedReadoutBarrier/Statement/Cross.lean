module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Readout

/-!
# Coherent comparison for two separately compiled layers

A closed blueprint for the two-outcome case of the analytic argument.
Here A and B already include the two layer weights. The variables u and v
are the two components of a vector on a reference qubit and the whole output
space. Neither orthogonality nor normalization of the components is needed.
The proof specializes the block estimate to the normalized Hadamard transform.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section



def Claim.cross_layer : Prop :=
  ∀ (α : Type) [Fintype α] (A B : Fin 2 → Op α) (β δ : ℝ),
    0 ≤ δ → (∀ b, (A b).IsHermitian) → (∀ c, (B c).IsHermitian) →
    (∀ b c w, β * vectorNormSq w ≤ energy (A b + B c) w) →
    (∀ b c w, vectorNormSq ((A b * B c - B c * A b) *ᵥ w) ≤
      δ^2 * vectorNormSq w) →
    ∀ u v : α → ℂ,
      (β - 2 * Real.sqrt (δ / Real.sqrt 2)) * (vectorNormSq u + vectorNormSq v) ≤
        energy (A 0) u + energy (A 1) v +
        (energy (B 0) (u + v) + energy (B 1) (u - v)) / 2

end
end TruthMines.Results.DistributedReadoutBarrier

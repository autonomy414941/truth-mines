module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Distance

/-!
# Root-energy comparison for a coded program

The same unitary works for all normalized mixtures of projectors. This
controls the NO energy at quadratic order in 1/d when YES energy is
arbitrarily small.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section



def projective {α : Type} [Fintype α] {m : ℕ} (Y : Fin m → Op α) : Prop :=
  ∀ i, (Y i).IsHermitian ∧ Y i * Y i = Y i

def Claim.root_distance : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (d r m : ℕ) (H : ℕ → Fin m → Op α)
    (ends : Fin m → Finset ℕ), 1 < d → codedGraph d r H ends →
    projective (H 0) → projective (H r) →
    ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i v, vectorNormSq (Uᴴ *ᵥ (H r i *ᵥ (U *ᵥ v)) - H 0 i *ᵥ v) ≤
        decay d ^ 2 * vectorNormSq v) ∧
      ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        ∀ v, vectorNormSq v = 1 →
          |Real.sqrt (energy (program (H r) p) (U *ᵥ v)) -
            Real.sqrt (energy (program (H 0) p) v)| ≤ decay d

end
end TruthMines.Results.DistributedReadoutBarrier

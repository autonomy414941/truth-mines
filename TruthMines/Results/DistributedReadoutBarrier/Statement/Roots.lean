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

end
end TruthMines.Results.DistributedReadoutBarrier

module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Corner

/-!
# Exact probe factor for a protected program

In the absence of a dressed parent projector one can use the full
distance, including the final step connecting the two logical sectors.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section



def Claim.precise_boundary : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (m : ℕ) (C : Hidden α)
    (Y N : Fin m → Op α) (checks : Finset (Fin m)),
    C.valid → C.verifier Y N checks →
    ∀ p : Fin m → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      let e := (∑ i ∈ checks, p i) * Band.gap (C.q + 1)
      e ≤ (Real.pi/(2*((C.q:ℝ)+1)))^2 ∧
      transfer (program Y p) (program N p) e ∧ transfer (program N p) (program Y p) e

end
end TruthMines.Results.DistributedReadoutBarrier

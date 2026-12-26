module

public import TruthMines.Results.ReadableSwap.Statement
import TruthMines.Results.ReadableSwap.Lower

/-!
# Proof of the space lower bound for k-set agreement with readable swaps
-/

namespace TruthMines.Results.ReadableSwap

/-- An n-process obstruction-free one-shot k-set agreement algorithm
on r readable swaps must satisfy n < (k+1)(k+3)(r+1)². -/
public theorem lower : Claim.lower := by
  intro V S n k r D _ hk M hs g
  classical
  let : LinearOrder D := LinearOrder.lift' (Fintype.equivFin D) (Fintype.equivFin D).injective
  have h := below_threshold hk M hs g
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact lt_of_lt_of_le h (threshold_le k r)

end TruthMines.Results.ReadableSwap

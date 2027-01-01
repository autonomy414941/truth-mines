module

public import TruthMines.Results.SetAgreement.Statement
import TruthMines.Results.SetAgreement.Sharp

/-!
# Proof of the sharp register bound for one-shot set agreement
-/

namespace TruthMines.Results.SetAgreement

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

/-- Obstruction-free one-shot k-set agreement needs at least n − k + 1
registers, even allowing full-bank read-only inspections. -/
public theorem sharp : Claim.sharp := by
  classical
  intro n k r hk hn V S M hs ho
  by_contra ht
  let i : Fin n := ⟨0,by omega⟩
  let : Nonempty (Fin n × ℕ × S) := ⟨M.tracked.start i i⟩
  obtain ⟨_,h⟩ := ho.regular.labeling hs.tracked (by simp; omega) (by simpa)
  have := h.bound
  simp only [Fintype.card_fin] at this
  omega

end TruthMines.Results.SetAgreement

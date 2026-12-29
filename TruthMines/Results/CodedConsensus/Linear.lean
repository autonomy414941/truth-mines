module

public import TruthMines.Results.CodedConsensus.Walsh
public import TruthMines.Results.CodedConsensus.Safety
public import TruthMines.Results.CodedConsensus.Progress

/-!
# Linear space for n-valued consensus using binary registers

At most 24n data bits suffice. The two other arrays have n bits each.
All three arrays consist of ordinary single-bit read/write registers.
-/

@[expose] public section

namespace TruthMines.Results.CodedConsensus

/-- For every positive n, named n-process n-valued obstruction-free
consensus is solvable with at most 26n shared binary registers. -/
theorem linear_proof (n : ℕ) (hn : 0 < n) : Linear n := by
  obtain ⟨Y,f,d,K,size⟩ := short_code hn
  refine ⟨Address n Y,Phase n Y,inferInstance,inferInstance,K.protocol,?_,
    K.safe hn,K.progress⟩
  simp only [Address,Fintype.card_sum,Fintype.card_fin]
  omega

end TruthMines.Results.CodedConsensus

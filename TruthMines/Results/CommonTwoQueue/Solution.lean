module

public import TruthMines.Results.CommonTwoQueue.Statement
import TruthMines.Results.CommonTwoQueue.Queue

/-!
# Solution for an exact wait-free FIFO queue from registers and test-and-set
-/

namespace TruthMines.Results.CommonTwoQueue

public theorem waitFreeExactFIFO : Claim.waitFreeExactFIFO := fun n hn => by
  have pos : 0 < n := by omega
  exact ⟨Queue.binary n, Queue.binary_effective n, Queue.binary_correct pos,
    ⟨Frame.controller pos (Queue.binary_effective n)⟩⟩

end TruthMines.Results.CommonTwoQueue

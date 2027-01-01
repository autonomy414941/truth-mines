module

public import TruthMines.Results.AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `MMMM` (`[0, 16)`)

Verifies all 3,976 upper-triangular Cholesky inequalities `(i, j)` with `0 ≤ i < 16`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

@[expose] public section

namespace TruthMines.Results.AlpernRendezvous

theorem lowerCert_checkPrefixMMMM : TruthMines.Core.Verification.KroneckerPacking.checkUpperRange RowData.idx checkPair 0 16 allRows = true := by
  decide +kernel

end TruthMines.Results.AlpernRendezvous

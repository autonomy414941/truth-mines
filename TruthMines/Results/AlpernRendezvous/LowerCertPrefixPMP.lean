module

public import TruthMines.Results.AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `PMP` (`[160, 192)`)

Verifies all 2,576 upper-triangular Cholesky inequalities `(i, j)` with `160 ≤ i < 192`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

@[expose] public section

namespace TruthMines.Results.AlpernRendezvous

theorem lowerCert_checkPrefixPMP : TruthMines.Core.Verification.KroneckerPacking.checkUpperRange RowData.idx checkPair 160 192 allRows = true := by
  decide +kernel

end TruthMines.Results.AlpernRendezvous

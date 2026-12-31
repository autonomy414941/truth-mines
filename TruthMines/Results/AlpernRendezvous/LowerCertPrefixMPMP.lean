module

public import TruthMines.Results.AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `MPMP` (`[80, 96)`)

Verifies all 2,696 upper-triangular Cholesky inequalities `(i, j)` with `80 ≤ i < 96`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

@[expose] public section

namespace TruthMines.Results.AlpernRendezvous

theorem lowerCert_checkPrefixMPMP : TruthMines.Core.Verification.KroneckerPacking.checkUpperRange RowData.idx checkPair 80 96 allRows = true := by
  decide +kernel

end TruthMines.Results.AlpernRendezvous

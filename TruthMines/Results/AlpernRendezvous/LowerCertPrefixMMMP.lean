module

public import TruthMines.Results.AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `MMMP` (`[16, 32)`)

Verifies all 3,720 upper-triangular Cholesky inequalities `(i, j)` with `16 ≤ i < 32`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

@[expose] public section

namespace TruthMines.Results.AlpernRendezvous

theorem lowerCert_checkPrefixMMMP : TruthMines.Core.Verification.KroneckerPacking.checkUpperRange RowData.idx checkPair 16 32 allRows = true := by
  decide +kernel

end TruthMines.Results.AlpernRendezvous

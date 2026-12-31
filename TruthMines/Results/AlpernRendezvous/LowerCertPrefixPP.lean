module

public import TruthMines.Results.AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `PP` (`[192, 256)`)

Verifies all 2,080 upper-triangular Cholesky inequalities `(i, j)` with `192 ≤ i < 256`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

@[expose] public section

namespace TruthMines.Results.AlpernRendezvous

theorem lowerCert_checkPrefixPP : TruthMines.Core.Verification.KroneckerPacking.checkUpperRange RowData.idx checkPair 192 256 allRows = true := by
  decide +kernel

end TruthMines.Results.AlpernRendezvous

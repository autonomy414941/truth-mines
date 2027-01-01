module

public import TruthMines.Results.AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `MMPM` (`[32, 48)`)

Verifies all 3,464 upper-triangular Cholesky inequalities `(i, j)` with `32 ≤ i < 48`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

@[expose] public section

namespace TruthMines.Results.AlpernRendezvous

theorem lowerCert_checkPrefixMMPM : TruthMines.Core.Verification.KroneckerPacking.checkUpperRange RowData.idx checkPair 32 48 allRows = true := by
  decide +kernel

end TruthMines.Results.AlpernRendezvous

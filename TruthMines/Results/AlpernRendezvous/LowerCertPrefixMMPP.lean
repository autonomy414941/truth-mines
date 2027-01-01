module

public import TruthMines.Results.AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `MMPP` (`[48, 64)`)

Verifies all 3,208 upper-triangular Cholesky inequalities `(i, j)` with `48 ≤ i < 64`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

@[expose] public section

namespace TruthMines.Results.AlpernRendezvous

theorem lowerCert_checkPrefixMMPP : TruthMines.Core.Verification.KroneckerPacking.checkUpperRange RowData.idx checkPair 48 64 allRows = true := by
  decide +kernel

end TruthMines.Results.AlpernRendezvous

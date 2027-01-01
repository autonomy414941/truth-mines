module

public import TruthMines.Results.AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `PMM` (`[128, 160)`)

Verifies all 3,600 upper-triangular Cholesky inequalities `(i, j)` with `128 ≤ i < 160`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

@[expose] public section

namespace TruthMines.Results.AlpernRendezvous

theorem lowerCert_checkPrefixPMM : TruthMines.Core.Verification.KroneckerPacking.checkUpperRange RowData.idx checkPair 128 160 allRows = true := by
  decide +kernel

end TruthMines.Results.AlpernRendezvous

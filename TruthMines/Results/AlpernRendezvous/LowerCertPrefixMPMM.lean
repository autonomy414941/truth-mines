module

public import TruthMines.Results.AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `MPMM` (`[64, 80)`)

Verifies all 2,952 upper-triangular Cholesky inequalities `(i, j)` with `64 ≤ i < 80`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

@[expose] public section

namespace TruthMines.Results.AlpernRendezvous

theorem lowerCert_checkPrefixMPMM : TruthMines.Core.Verification.KroneckerPacking.checkUpperRange RowData.idx checkPair 64 80 allRows = true := by
  decide +kernel

end TruthMines.Results.AlpernRendezvous

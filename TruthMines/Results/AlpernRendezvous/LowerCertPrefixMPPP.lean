module

public import TruthMines.Results.AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `MPPP` (`[112, 128)`)

Verifies all 2,184 upper-triangular Cholesky inequalities `(i, j)` with `112 ≤ i < 128`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

@[expose] public section

namespace TruthMines.Results.AlpernRendezvous

theorem lowerCert_checkPrefixMPPP : TruthMines.Core.Verification.KroneckerPacking.checkUpperRange RowData.idx checkPair 112 128 allRows = true := by
  decide +kernel

end TruthMines.Results.AlpernRendezvous

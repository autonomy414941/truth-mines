module

public import TruthMines.Results.AlpernRendezvous.Statement
import TruthMines.Results.AlpernRendezvous.DirectedLower
import TruthMines.Results.AlpernRendezvous.LowerCert
import TruthMines.Results.AlpernRendezvous.UpperCert

/-!
# Proofs for Alpern's Symmetric Rendezvous Value on the Line
-/

set_option autoImplicit false

namespace TruthMines.Results.AlpernRendezvous

/-- World-record lower bound on the directed-line symmetric rendezvous value `R_U`:
`4.199 = 4199 / 1000 ≤ R_U` (beating Han–Du–Vera–Zuluaga 2008's `4.1520` by `0.0470`),
proved via the `n = 9` (`K = 256`, `B = 100000`) Z₂-symmetric integer Cholesky certificate
without assuming existence of an optimal mixed strategy. -/
public theorem alpernDirectedRendezvousLowerBound : Claim.alpernDirectedRendezvousLowerBound := by
  have h := directedRendezvousValue_ge_of_cholesky_blocks 9 (by decide) 4199 1000 100000
    (by decide) (by decide) (by exact_mod_cast (by decide : 4199 < 9 * 1000))
    lowerCertLp lowerCertLm lowerCert_hA lowerCert_hC
  simpa [Claim.alpernDirectedRendezvousLowerBound] using h

/-- World-record lower bound on Alpern's symmetric rendezvous value on the line:
`4.199 = 4199 / 1000 ≤ R^s` (beating Han–Du–Vera–Zuluaga 2008's `4.1520` by `0.0470`). -/
public theorem alpernSymmetricRendezvousLowerBound : Claim.alpernSymmetricRendezvousLowerBound :=
  le_trans alpernDirectedRendezvousLowerBound directedRendezvousValue_le_symmetricRendezvousValue

/-- World-record upper bound on Alpern's symmetric rendezvous value on the line:
`R^s ≤ 4.25452` (beating Han–Du–Vera–Zuluaga 2008's `4.2574` by `0.00288`). -/
public theorem alpernSymmetricRendezvousUpperBound : Claim.alpernSymmetricRendezvousUpperBound :=
  symmetricRendezvousValue_le

end TruthMines.Results.AlpernRendezvous

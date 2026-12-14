module

public import TruthMines.HadamardOpenOrders.SignedAutomorphisms

/-!
# The prime power square case of the Hadamard conjecture

The proposed target is the remaining residue class identified by Leung, Ma and Schmidt,
*New Hadamard matrices of order 4p² obtained from Jacobi sums of order 16*, Introduction,
and Kline, *Hadamard matrices of order 2^s q² for prime powers q ≡ 3 (mod 4)*, Section 1.
No construction or proof is claimed here.
-/

@[expose] public section

namespace TruthMines.HadamardGeneralOrders

open HadamardOpenOrders

/-- The order required by Paley's conjecture at odd prime power squares in
the unresolved residue class. No extra power of two is allowed. -/
def PrimePowerSquareTarget : Prop :=
  ∀ p e : ℕ, p.Prime → 0 < e → p ^ e % 8 = 7 →
    ∃ H : Matrix (Fin (4 * (p ^ e) ^ 2)) (Fin (4 * (p ^ e) ^ 2)) ℤ,
      IsHadamardMatrix (4 * (p ^ e) ^ 2) H

end TruthMines.HadamardGeneralOrders

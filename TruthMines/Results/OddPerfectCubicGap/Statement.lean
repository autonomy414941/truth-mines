module

public import Mathlib.Data.Nat.Log
public import TruthMines.Results.OddPerfectPrimeMultiplicity.Statement

/-!
# Statements for the Stretched-Exponential Cubic Gap for Odd Perfect Numbers

States `Claim.prime_divisor_cubic_gap`: for every odd perfect number `N` and every prime divisor
`q`, the cubic ratio `N / q³` grows at least as a stretched exponential in the bit length of `N`.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectCubicGap

open TruthMines.Results.OddPerfectPrimeMultiplicity

/-! ## Claims -/

/-- An explicit saving beyond the cubic bound for odd perfect numbers.
One may take any whole number `k` up to the 31st root of the binary
logarithm of `N` divided by 512. -/
def Claim.prime_divisor_cubic_gap : Prop :=
  ∀ {N q k : ℕ}, IsOddPerfect N →
    q.Prime → q ∣ N → (512 * k) ^ 31 ≤ Nat.log 2 N →
    q ^ 3 * 2 ^ k ≤ 8192 * N

end TruthMines.Results.OddPerfectCubicGap

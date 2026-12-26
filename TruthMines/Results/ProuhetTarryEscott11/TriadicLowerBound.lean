module

public import TruthMines.Results.ProuhetTarryEscott11.Defs
public import TruthMines.Results.ProuhetTarryEscottDivisibility.SmallPrimes

/-!
# Universal 3⁶ lower bound for size-11 ideal pairs over the 3-adic integers

The general p-adic threshold theorem applies with 3² ≤ 10. The factorial
10! supplies four more factors of three.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscott11

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Every size-11 ideal PTE constant over the 3-adic integers is divisible by 3⁶. -/
theorem padic3_pow_6_dvd_of_isIdealPtePolyPair11_proof
    {x y : Fin 11 → ℤ_[3]} {c : ℤ_[3]} (h : IsIdealPtePolyPair x y c) :
    (3 : ℤ_[3]) ^ 6 ∣ c := by
  apply dvd_trans _ (TruthMines.Results.ProuhetTarryEscottDivisibility.Padic.three_factorial
    (k := 10) (s := 1) h.2 (by decide))
  exact ⟨44800, by norm_num [Nat.factorial]⟩

end TruthMines.Results.ProuhetTarryEscott11

module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TruthMines.Core.Algebra.IdealPte

/-!
# Statements for the Ideal Prouhet–Tarry–Escott Problem at Size 11 (`ℤ_[3]` Resolution)

Re-exports the ideal PTE vocabulary from `TruthMines.Core.Algebra.IdealPte`, defines
`HasVanishingOddMomentsUpTo`, `IsIdealIntegerPte11`, and `IsSymmetricIdealIntegerPte11`, and
states `Claim.padic3_pow_6_dvd_of_isIdealPtePolyPair11`,
`Claim.triadic_size11_ideal_pte_power_dvd_iff`, and `Claim.triadicIdealPte11SharpnessTheorem`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscott11

export TruthMines.Core.Algebra.IdealPte (tuplePowerSum HasEqualPowerSumsUpTo monicTuplePoly
  IsIdealPtePolyPair HasPointwisePolyDiff)

/-- An `n`-tuple `a` has vanishing odd moments `1, 3, ..., 2m + 1`, the moment condition for an
odd-size symmetric PTE pair `(a, -a)`. -/
def HasVanishingOddMomentsUpTo {R : Type*} [CommRing R] {n : ℕ}
    (m : ℕ) (a : Fin n → R) : Prop :=
  ∀ r : ℕ, r ≤ m → tuplePowerSum (2 * r + 1) a = 0

/-- Ideal size-11 integer PTE solution in full generality (no symmetry assumed). -/
def IsIdealIntegerPte11 (x y : Fin 11 → ℤ) (c : ℤ) : Prop :=
  c ≠ 0 ∧ HasEqualPowerSumsUpTo 10 x y ∧ HasPointwisePolyDiff x y c

/-- Symmetric ideal size-11 integer PTE solution `(a, -a)` with constant `c ≠ 0`. -/
def IsSymmetricIdealIntegerPte11 (a : Fin 11 → ℤ) (c : ℤ) : Prop :=
  c ≠ 0 ∧ HasVanishingOddMomentsUpTo 4 a ∧ HasPointwisePolyDiff a (fun i => -a i) c

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ## Claims -/

/-- Every size-11 ideal PTE constant over the `3`-adic integers is divisible by `3^6`. -/
def Claim.padic3_pow_6_dvd_of_isIdealPtePolyPair11 : Prop :=
  ∀ {x y : Fin 11 → ℤ_[3]} {c : ℤ_[3]}, IsIdealPtePolyPair x y c →
    (3 : ℤ_[3]) ^ 6 ∣ c

/-- Exact universal triadic exponent characterization at size 11 over `ℤ_[3]`:
`(3 : ℤ_[3])^e ∣ c` for every size-11 ideal PTE pair iff `e ≤ 6`. -/
def Claim.triadic_size11_ideal_pte_power_dvd_iff : Prop :=
  ∀ (e : ℕ),
    (∀ (x y : Fin 11 → ℤ_[3]) (c : ℤ_[3]),
      IsIdealPtePolyPair x y c → (3 : ℤ_[3]) ^ e ∣ c) ↔ e ≤ 6

/-- Settled `p = 3` resolution and exact `v₃ = 6` sharpness theorem at size 11 over `ℤ_[3]`:
both universal optimality `e ≤ 6` and an explicit symmetric `3`-adic witness `(r, -r)` with
pairwise-distinct, non-opposite roots and exact valuation `v₃(c) = 6`. -/
def Claim.triadicIdealPte11SharpnessTheorem : Prop :=
  (∀ (e : ℕ),
    (∀ (x y : Fin 11 → ℤ_[3]) (c : ℤ_[3]),
      IsIdealPtePolyPair x y c → (3 : ℤ_[3]) ^ e ∣ c) ↔ e ≤ 6) ∧
  (∃ (r : Fin 11 → ℤ_[3]) (c : ℤ_[3]),
    IsIdealPtePolyPair r (fun i => -r i) c ∧
    HasVanishingOddMomentsUpTo 4 r ∧
    HasEqualPowerSumsUpTo 10 r (fun i => -r i) ∧
    (∀ i j : Fin 11, i ≠ j → r i ≠ r j) ∧
    (∀ i j : Fin 11, r i ≠ -r j) ∧
    (3 : ℤ_[3]) ^ 6 ∣ c ∧ ¬ (3 : ℤ_[3]) ^ 7 ∣ c)

end TruthMines.Results.ProuhetTarryEscott11

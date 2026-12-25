module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Statements for Simultaneous Totient and Divisor-Sum Jumps Across Shifts

Declares `divisorSum`, `SimultaneousJump`, `IsCompositeNat`, `omegaCount`, `IsProdOf4Primes`,
and the five headline claims advancing Blume and Mayle (`arXiv:2612.11267v1`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TotientDivisorJumpShifts

/-- Sum of positive divisors `σ₁(n)` of a natural number `n`. -/
def divisorSum (n : ℕ) : ℕ :=
  ArithmeticFunction.sigma 1 n

/-- Simultaneous totient and sum-of-divisors jump of shift `h` at `n`:
`φ(n + h) = φ(n) + h` and `σ(n + h) = σ(n) + h`. -/
def SimultaneousJump (n h : ℕ) : Prop :=
  Nat.totient (n + h) = Nat.totient n + h ∧ divisorSum (n + h) = divisorSum n + h

/-- Composite natural numbers (`m ≥ 2` and not prime). -/
def IsCompositeNat (m : ℕ) : Prop :=
  2 ≤ m ∧ ¬ Nat.Prime m

/-- Number of prime factors counted with multiplicity (`Ω(m)`). -/
def omegaCount (m : ℕ) : ℕ := m.primeFactorsList.length

/-- Predicate that `m` is a product of four distinct primes `a < b < c < d`. -/
def IsProdOf4Primes (m a b c d : ℕ) : Prop :=
  Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ Nat.Prime d ∧
    a < b ∧ b < c ∧ c < d ∧ m = a * b * c * d

/-! ## Claims -/

/-- Unconditional primality characterization for shifts not divisible by `4`. -/
def Claim.unconditionalNonMultipleOf4JumpPrimality : Prop :=
  ∀ n h : ℕ, 2 ≤ n → 1 ≤ h → ¬ 4 ∣ h →
    (SimultaneousJump n h ↔ Nat.Prime n ∧ Nat.Prime (n + h))

/-- Prime-square endpoint exclusion and composite prime-power pair exclusion for all `h ≥ 1`. -/
def Claim.primeSquareSimultaneousJumpExclusion : Prop :=
  (∀ p n h : ℕ, Nat.Prime p → 1 ≤ n → 1 ≤ h →
    ¬ SimultaneousJump (p ^ 2) h ∧ (n + h = p ^ 2 → ¬ SimultaneousJump n h)) ∧
  (∀ p q a b h : ℕ, Nat.Prime p → Nat.Prime q → 2 ≤ a → 2 ≤ b → 1 ≤ h →
    p ^ a + h = q ^ b → ¬ SimultaneousJump (p ^ a) h)

/-- Sharp `Ω ≤ 3` non-squarefree minimal shift (`h = 852`) and Blume–Mayle Theorem 1 counterexample. -/
def Claim.nonSquarefreeFactorCount3MinimalShift : Prop :=
  (∀ n h : ℕ, 2 ≤ n → 1 ≤ h →
    omegaCount n ≤ 3 → omegaCount (n + h) ≤ 3 →
    (¬ Squarefree n ∨ ¬ Squarefree (n + h)) →
    SimultaneousJump n h → 852 ≤ h) ∧
  SimultaneousJump 2431 852 ∧ ¬ 8 ∣ 852

/-- Universal `32 ∣ h` divisibility for four-prime simultaneous jumps, with even witness at `h = 768`. -/
def Claim.shiftDivisibleBy32Of4Primes : Prop :=
  (∀ n h p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℕ,
    IsProdOf4Primes n p₁ p₂ p₃ p₄ →
    IsProdOf4Primes (n + h) q₁ q₂ q₃ q₄ →
    1 ≤ h → SimultaneousJump n h → 32 ∣ h) ∧
  SimultaneousJump (2 * 379 * 1009 * 1069) 768

/-- Ideal degree-3 Prouhet–Tarry–Escott four-prime threshold (`h = 5760`, OEIS `A022012`). -/
def Claim.idealPteThresholdFor4Primes : Prop :=
  (∀ n h p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℕ,
    IsProdOf4Primes n p₁ p₂ p₃ p₄ →
    IsProdOf4Primes (n + h) q₁ q₂ q₃ q₄ →
    1 ≤ h → SimultaneousJump n h →
    p₁ + p₂ + p₃ + p₄ = q₁ + q₂ + q₃ + q₄ →
    576 ∣ h ∧ 5760 ≤ h ∧
      (h = 5760 ↔
        q₁ = p₁ + 2 ∧ q₂ = p₁ + 6 ∧ p₂ = p₁ + 12 ∧ p₃ = p₁ + 14 ∧
        q₃ = p₁ + 20 ∧ q₄ = p₁ + 24 ∧ p₄ = p₁ + 26)) ∧
  SimultaneousJump 657169 5760

end TruthMines.Results.TotientDivisorJumpShifts

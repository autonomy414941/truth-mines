module

public import TruthMines.Results.SierpinskiSelfridgeCoverings.Statement

/-!
# Statements for the Riesel Number Problem

Defines Riesel prime covering sets `IsRieselPrimeCoveringSet` and the odd-square progression
parameters `oddSqRieselBaseRoot`, `oddSqRieselRootStep`, together with the settled minimum
covering cardinality barrier, odd-square progression Riesel family, and PrimeGrid candidate
order-barrier claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.RieselNumberProblem

open TruthMines.Results.SierpinskiSelfridgeCoverings

/-- A finite set of primes `S` is a Riesel prime covering set for `k` if every term `k * 2^n - 1`
(`n ≥ 1`) is divisible by at least one prime `p ∈ S`. -/
def IsRieselPrimeCoveringSet (k : ℕ) (S : Finset ℕ) : Prop :=
  (∀ p ∈ S, Nat.Prime p) ∧ ∀ n : ℕ, 1 ≤ n → ∃ p ∈ S, p ∣ k * 2 ^ n - 1

def oddSqRieselBaseRoot : ℕ :=
  592891586222273239086168640638034057066301497065577091769611150130890145

def oddSqRieselRootStep : ℕ :=
  862473088453662576149636549722325263916780000555718427116454550632755090

/-- **Unconditional Six-Prime Minimum Covering Cardinality Barrier and Sharpness**. -/
def Claim.rieselMinimumCoveringCardinalityBarrier : Prop :=
  (∀ (k : ℕ) (S : Finset ℕ), 1 ≤ k → IsRieselPrimeCoveringSet k S → 6 ≤ S.card) ∧
  (∀ (k : ℕ) (S : Finset ℕ), IsPrimeCoveringSet k S → 6 ≤ S.card) ∧
  (IsRieselPrimeCoveringSet 509203 ({3, 5, 7, 13, 17, 241} : Finset ℕ) ∧
    ({3, 5, 7, 13, 17, 241} : Finset ℕ).card = 6)

/-- **Exact Odd-Square Progression Riesel Family with Roots Divisible by `15` and Sequence Terms Coprime to `15`**. -/
def Claim.oddSquareProgressionRieselFamily : Prop :=
  ∀ t : ℕ,
    let m := oddSqRieselBaseRoot + t * oddSqRieselRootStep
    15 ∣ m ∧ IsRieselNumber (m ^ 2) ∧
      ∀ n : ℕ, Nat.Coprime (m ^ 2 * 2 ^ n - 1) 15 ∧
        ¬ 3 ∣ m ^ 2 * 2 ^ n - 1 ∧ ¬ 5 ∣ m ^ 2 * 2 ^ n - 1

/-- **Quantitative High-Order Prime-Covering Barriers on Open PrimeGrid Riesel Candidates**. -/
def Claim.primeGridRieselCandidatesOrderBarrier : Prop :=
  (∀ S : Finset ℕ, IsRieselPrimeCoveringSet 23669 S →
    8051910836802838693919063 ≤
      (S.filter (fun r => r ≠ 2 ∧ 7365083296027 ^ 2 ∣ multOrderTwo r)).card) ∧
  (∀ S : Finset ℕ, IsRieselPrimeCoveringSet 31859 S →
    64778 ≤ (S.filter (fun r => r ≠ 2 ∧ 661 ^ 2 ∣ multOrderTwo r)).card) ∧
  (∀ S : Finset ℕ, IsRieselPrimeCoveringSet 81041 S →
    7293177618656599084266 ≤
      (S.filter (fun r => r ≠ 2 ∧ 33513911 ^ 3 ∣ multOrderTwo r)).card) ∧
  (∀ S : Finset ℕ, IsRieselPrimeCoveringSet 121889 S →
    1493633013314520208287467705232 ≤
      (S.filter (fun r => r ≠ 2 ∧ 23902424041 ^ 3 ∣ multOrderTwo r)).card) ∧
  (∀ S : Finset ℕ, IsRieselPrimeCoveringSet 129007 S →
    42269329822029 ≤
      (S.filter (fun r => r ≠ 2 ∧ 64439 ^ 3 ∣ multOrderTwo r)).card)

end TruthMines.Results.RieselNumberProblem

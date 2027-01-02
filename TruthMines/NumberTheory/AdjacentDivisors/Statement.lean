module

public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Bounds.Defs

/-!
# Definitions and Claims for Least Preimages of OEIS A251758 (`adjacentDivisorRatio`)

Defines `adjacentDivisorRatio` (definitionally equal to `OeisA251758.a` in
`FormalConjectures/OEIS/251758.lean`), `IsLeastNat`, `IsPrime`, `kthPrimorial` (matching
`Nat.kthPrimorial` in `FormalConjecturesForMathlib/Data/Nat/Prime/Nth.lean`), and all 14 proved
least-preimage claims.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.NumberTheory.AdjacentDivisors

/-- OEIS A251758: `floor(n^2 / sum_i d_i * d_{i+1})` over sorted divisors `d_i` of `n`.
Definitionally equal to `OeisA251758.a` in `FormalConjectures/OEIS/251758.lean`. -/
def adjacentDivisorRatio (n : Nat) : Nat :=
  let divisorsList : List Nat := (List.range (n + 1)).filter (· ∣ n)
  let sList : List Nat :=
    (divisorsList.zip divisorsList.tail).map (fun p : Nat × Nat => p.fst * p.snd)
  let s : Nat := sList.sum
  if s = 0 then 0 else n ^ 2 / s

/-- Least element of a predicate on `Nat` (definitionally equal to Mathlib's `IsLeast {x | P x} n`). -/
def IsLeastNat (P : Nat → Prop) (n : Nat) : Prop :=
  P n ∧ ∀ x, P x → n ≤ x

/-- Elementary primality predicate (equivalent to Mathlib's `Nat.Prime`). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Product of the first `k` primes (0-indexed: `kthPrimorial 4 = 2 * 3 * 5 * 7`).
Matches `Nat.kthPrimorial` in `FormalConjecturesForMathlib/Data/Nat/Prime/Nth.lean`. -/
noncomputable def kthPrimorial (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-! ## Settled questions -/

/-- Exact Mathlib/FormalConjectures statement of `OeisA251758.conjecture`:
the least `x ≥ 2` with `a(x) = 8` is `kthPrimorial 12 / kthPrimorial (primeCounting' 8)`. -/
def LeastPreimageEightPrimorialQuotient : Prop :=
  IsLeast {x : ℕ | 2 ≤ x ∧ adjacentDivisorRatio x = 8}
    (kthPrimorial 12 / kthPrimorial (Nat.primeCounting' 8))

/-- Concrete numerical form of `OeisA251758.conjecture`: least `x ≥ 2` with `a(x) = 8` is
`35336848261 = 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37`. -/
def LeastPreimageEight : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 8) 35336848261

/-- Every prime `p` is the least `x ≥ 2` with `adjacentDivisorRatio x = p`. -/
def LeastPreimagePrime : Prop :=
  ∀ p, IsPrime p → IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = p) p

/-- For every prime `p ≥ 5`, `p ^ 2` is the least `x ≥ 2` with `adjacentDivisorRatio x = p - 1`. -/
def LeastPreimagePrimePred : Prop :=
  ∀ p, IsPrime p → 5 ≤ p → IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = p - 1) (p ^ 2)

def LeastPreimageNine : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 9) 2431

def LeastPreimageFourteen : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 14) 6678671

def LeastPreimageFifteen : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 15) 7429

def LeastPreimageTwenty : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 20) 31367009

def LeastPreimageTwentyOne : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 21) 20677

def LeastPreimageTwentyFive : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 25) 146078888479

def LeastPreimageTwentySix : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 26) 1363783

def LeastPreimageTwentySeven : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 27) 33263

def LeastPreimageTwentyFour : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 24) 14422893781144475428099

/-- `m = 24` is attained by `14422893781144475428099 = 29 * 31 * ... * 79`. -/
def TwentyFourAttained : Prop :=
  ∃ x, 2 ≤ x ∧ adjacentDivisorRatio x = 24

/-! ## Claims -/

def Claim.leastPreimageEightPrimorialQuotient_proved : Prop := LeastPreimageEightPrimorialQuotient
def Claim.leastPreimage8_proved : Prop := LeastPreimageEight
def Claim.leastPreimagePrime_proved : Prop := LeastPreimagePrime
def Claim.leastPreimagePrimePred_proved : Prop := LeastPreimagePrimePred
def Claim.leastPreimage9_proved : Prop := LeastPreimageNine
def Claim.leastPreimage14_proved : Prop := LeastPreimageFourteen
def Claim.leastPreimage15_proved : Prop := LeastPreimageFifteen
def Claim.leastPreimage20_proved : Prop := LeastPreimageTwenty
def Claim.leastPreimage21_proved : Prop := LeastPreimageTwentyOne
def Claim.leastPreimage25_proved : Prop := LeastPreimageTwentyFive
def Claim.leastPreimage26_proved : Prop := LeastPreimageTwentySix
def Claim.leastPreimage27_proved : Prop := LeastPreimageTwentySeven
def Claim.leastPreimage24_proved : Prop := LeastPreimageTwentyFour
def Claim.value24Attained_proved : Prop := TwentyFourAttained

end TruthMines.NumberTheory.AdjacentDivisors

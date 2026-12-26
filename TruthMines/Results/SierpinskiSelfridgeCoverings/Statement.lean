module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Statements for the Sierpiński Number Problem and Selfridge's Conjecture

Defines compositeness, Sierpiński/Riesel/Brier numbers (and base-`b` generalizations), prime
covering sets, multiplicative order of `2` modulo `p` (`multOrderTwo`), and the Clavier/Izotov
progression constants, together with the settled prime-covering barrier and landmark family claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.SierpinskiSelfridgeCoverings

/-- A natural number `m` is composite if `1 < m` and `m` is not prime. -/
def IsComposite (m : ℕ) : Prop :=
  1 < m ∧ ¬ Nat.Prime m

/-- A classical Sierpiński number is an odd integer `k` such that `k * 2^n + 1` is composite
for every `n ≥ 1` (Sierpiński 1960; OEIS A076336). -/
def IsSierpinskiNumber (k : ℕ) : Prop :=
  Odd k ∧ ∀ n : ℕ, 1 ≤ n → IsComposite (k * 2 ^ n + 1)

/-- A classical Riesel number is an odd integer `k` such that `k * 2^n - 1` is composite
for every `n ≥ 1` (Riesel 1956; OEIS A101036). -/
def IsRieselNumber (k : ℕ) : Prop :=
  Odd k ∧ ∀ n : ℕ, 1 ≤ n → IsComposite (k * 2 ^ n - 1)

/-- A Brier number is an odd integer that is simultaneously a Sierpiński number and a Riesel
number (Brier 1998; Filaseta–Finch–Kozek 2008). -/
def IsBrierNumber (k : ℕ) : Prop :=
  IsSierpinskiNumber k ∧ IsRieselNumber k

/-- Generalized `b`-Sierpiński number in base `b ≥ 2` (Virbalas 2026, Definition 1.1). -/
def IsBaseSierpinskiNumber (b k : ℕ) : Prop :=
  2 ≤ b ∧ Nat.Coprime (k + 1) (b - 1) ∧ ∀ n : ℕ, 1 ≤ n → IsComposite (k * b ^ n + 1)

/-- Generalized `b`-Riesel number in base `b ≥ 2` (Virbalas 2026, Definition 1.2). -/
def IsBaseRieselNumber (b k : ℕ) : Prop :=
  2 ≤ b ∧ Nat.Coprime (k - 1) (b - 1) ∧ ∀ n : ℕ, 1 ≤ n → IsComposite (k * b ^ n - 1)

/-- Generalized `b`-Brier number in base `b ≥ 2` (Virbalas 2026, Definition 1.3). -/
def IsBaseBrierNumber (b k : ℕ) : Prop :=
  IsBaseSierpinskiNumber b k ∧ IsBaseRieselNumber b k

/-- A finite set of primes `S` is a prime covering set for `k` if every term `k * 2^n + 1` (`n ≥ 1`)
is divisible by at least one prime `p ∈ S`. -/
def IsPrimeCoveringSet (k : ℕ) (S : Finset ℕ) : Prop :=
  (∀ p ∈ S, Nat.Prime p) ∧ ∀ n : ℕ, 1 ≤ n → ∃ p ∈ S, p ∣ k * 2 ^ n + 1

/-- Pure-`Nat` multiplicative order of `2` modulo `p`: the least `d > 0` with `2^d ≡ 1 [MOD p]`
(or `0` when no such `d` exists). -/
noncomputable def multOrderTwo (p : ℕ) : ℕ :=
  open Classical in
  if h : ∃ d : ℕ, 0 < d ∧ 2 ^ d ≡ 1 [MOD p] then Nat.find h else 0

def clavierBrierBase : ℕ := 3316923598096294713661
def clavierBrierStep : ℕ := 3770214739596601257962594704110
def izotovBaseRoot : ℕ := 702235206985
def izotovRootStep : ℕ := 2062087741470

/-- **High-Order and Multi-Thousand Cardinality Prime-Covering Barriers on Selfridge Candidates**. -/
def Claim.selfridgeCandidatesHighOrderCoveringBarrier : Prop :=
  (∀ (k : ℕ) (S : Finset ℕ),
    (k = 10223 ∨ k = 21181 ∨ k = 22699 ∨ k = 24737 ∨ k = 55459 ∨ k = 67607) →
    IsPrimeCoveringSet k S → ∃ p ∈ S, 300 < multOrderTwo p) ∧
  (∀ (k : ℕ) (S : Finset ℕ),
    (k = 21181 ∨ k = 24737 ∨ k = 55459 ∨ k = 67607) →
    IsPrimeCoveringSet k S → ∃ p ∈ S, 99008 ≤ multOrderTwo p) ∧
  (∀ (k : ℕ) (S : Finset ℕ),
    (k = 10223 ∨ k = 21181 ∨ k = 24737 ∨ k = 55459) →
    IsPrimeCoveringSet k S → 7574 ≤ S.card ∧ ∃ p ∈ S, 292681 ≤ multOrderTwo p)

/-- **Quintillion Cubic-Order Prime-Covering Lower Bound on Lowest Candidate `k = 21181`**. -/
def Claim.quintillionCubicOrderCoveringBoundLowestCandidate : Prop :=
  ∀ S : Finset ℕ, IsPrimeCoveringSet 21181 S →
    61253081766942584707 ≤ (S.filter (fun r => r ≠ 2 ∧ 9587737 ^ 3 ∣ multOrderTwo r)).card

/-- **Unconditional Zero-Loop Million Prime-Covering Lower Bound on Candidate `k = 55459`**. -/
def Claim.unconditionalQuadraticOrderCoveringBoundPenultimateCandidate : Prop :=
  ∀ S : Finset ℕ, IsPrimeCoveringSet 55459 S →
    1113551 ≤ (S.filter (fun r => r ≠ 2 ∧ 2113 ^ 2 ∣ multOrderTwo r)).card

/-- **Landmark Sierpiński, Riesel, Brier, and Fourth-Power Aurifeuillean Families**. -/
def Claim.landmarkBrierAndFourthPowerSierpinskiFamilies : Prop :=
  IsSierpinskiNumber 78557 ∧
  (Nat.Prime 271129 ∧ IsSierpinskiNumber 271129) ∧
  IsRieselNumber 509203 ∧
  (∀ m : ℕ, IsBrierNumber (clavierBrierBase + m * clavierBrierStep)) ∧
  (∀ m : ℕ, IsSierpinskiNumber ((izotovBaseRoot + m * izotovRootStep) ^ 4))

end TruthMines.Results.SierpinskiSelfridgeCoverings

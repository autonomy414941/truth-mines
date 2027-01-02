module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Finite.Basic

/-!
# Definitions and Claims for Carmichael's Totient Conjecture on the Mirror Family `X_{2^s q}`

Defines `totientFiberFinset`, `oddTotientFiberFinset`, `binarySupportAux`, `binarySupport`,
`fermatNumber`, `fermatProduct`, `fermatBitValid`, `mixedPrimeExponents`, `fermatSquareActive`,
`oddMirrorCardFormula`, `sierpinskiMirrorModulus`, and `sierpinskiMirrorResidue`, and declares
the three closed headline claims settling Open Problem 16 and Open Problem 16(a) of T.-X. He
(`arXiv:2610.34808`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.NumberTheory.CarmichaelTotientMirrorFamily

/-- Explicit computable finite preimage set `X_k = {n ∈ ℕ : φ(n) = k}` for `k ≥ 1`. -/
def totientFiberFinset (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * k ^ 2)).filter (fun n => n.totient = k)

/-- Explicit computable odd totient preimage set `O_k = {n ∈ ℕ : n % 2 = 1 ∧ φ(n) = k}` for `k ≥ 1`. -/
def oddTotientFiberFinset (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * k ^ 2)).filter (fun n => n % 2 = 1 ∧ n.totient = k)

def binarySupportAux : ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, _ => ∅
  | fuel + 1, j, n =>
      if n == 0 then ∅
      else
        let rest := binarySupportAux fuel (j + 1) (n / 2)
        if n % 2 == 1 then insert j rest else rest

/-- Binary bit-index support `B(d)` of `d : ℕ` (`∑_{j ∈ B(d)} 2^j = d`). -/
def binarySupport (d : ℕ) : Finset ℕ :=
  binarySupportAux d 0 d

/-- The `j`-th Fermat number `F_j = 2 ^ (2 ^ j) + 1`. -/
def fermatNumber (j : ℕ) : ℕ := 2 ^ (2 ^ j) + 1

/-- Canonical odd Fermat product `Φ(d) = ∏_{j ∈ B(d)} F_j`. -/
def fermatProduct (d : ℕ) : ℕ :=
  (binarySupport d).prod fermatNumber

/-- Predicate that every active bit `j ∈ B(d)` corresponds to a Fermat prime `F_j`. -/
def fermatBitValid (d : ℕ) : Prop :=
  ∀ j ∈ binarySupport d, (fermatNumber j).Prime

instance instDecidablePredFermatBitValid : DecidablePred fermatBitValid := by
  intro d
  dsimp [fermatBitValid]
  infer_instance

/-- Active mixed-prime exponent set `{a ∈ [1, t] : Prime (2^a q + 1) ∧ fermatBitValid (t - a)}`. -/
def mixedPrimeExponents (t q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 t).filter (fun a => (2 ^ a * q + 1).Prime ∧ fermatBitValid (t - a))

/-- Indicator predicate for the Fermat-square branch `q^2 ⋅ Φ(t - 2^j) ∈ O_{2^t q}`. -/
def fermatSquareActive (t q : ℕ) : Prop :=
  ∃ j : ℕ, q = fermatNumber j ∧ 2 ^ j ≤ t ∧
    j ∉ binarySupport (t - 2 ^ j) ∧ fermatBitValid (t - 2 ^ j)

instance instDecidableFermatSquareActive (t q : ℕ) : Decidable (fermatSquareActive t q) := by
  have heq :
      fermatSquareActive t q ↔
        ∃ j ∈ Finset.range (t + 1),
          q = fermatNumber j ∧ 2 ^ j ≤ t ∧
            j ∉ binarySupport (t - 2 ^ j) ∧ fermatBitValid (t - 2 ^ j) := by
    constructor
    · rintro ⟨j, hq, hle, hnot, hv⟩
      have hj_lt : j < t + 1 := by
        have : j < 2 ^ j := Nat.lt_two_pow_self
        omega
      exact ⟨j, Finset.mem_range.mpr hj_lt, hq, hle, hnot, hv⟩
    · rintro ⟨j, _, hq, hle, hnot, hv⟩
      exact ⟨j, hq, hle, hnot, hv⟩
  exact decidable_of_iff' _ heq

/-- Closed-form integer expression for `|O_{2^t q}|` across all `t ≥ 1` and all odd primes `q`. -/
def oddMirrorCardFormula (t q : ℕ) : ℕ :=
  (mixedPrimeExponents t q).card + (if fermatSquareActive t q then 1 else 0)

/-- The Sierpiński/Mendelsohn modulus `2^64 - 1`. -/
def sierpinskiMirrorModulus : ℕ := 18446744073709551615

/-- Explicit coprime residue modulo `2^64 - 1`. -/
def sierpinskiMirrorResidue : ℕ := 15511380746462593381

/-! ## Settled propositions -/

/-- **Exact Dyadic-Tower and Fermat-Binary Master Formula for `X_{2^s q}`**. -/
def CarmichaelMirrorFamilyMasterFormula : Prop :=
  (∀ F d : ℕ, (F % 2 = 1 ∧ F.totient = 2 ^ d) ↔ (fermatBitValid d ∧ F = fermatProduct d)) ∧
  (¬ (fermatNumber 5).Prime ∧ oddTotientFiberFinset (2 ^ 32) = ∅) ∧
  (∀ s q : ℕ, q.Prime → q % 2 = 1 → 1 ≤ s →
    (totientFiberFinset (2 ^ s * q)).card =
      2 * oddMirrorCardFormula s q +
        (Finset.Icc 1 (s - 1)).sum (fun t => oddMirrorCardFormula t q))

/-- **Unconditional Resolution of He's Open Problem 16(a): One-Step Escape and Complete `{0, 2}`
Dichotomy Collapse**. -/
def CarmichaelMirrorDichotomyCollapseResolution : Prop :=
  (∀ q s s' : ℕ, q.Prime → q % 2 = 1 → 1 ≤ s → s < s' →
    (totientFiberFinset (2 ^ s * q)).Nonempty →
    3 ≤ (totientFiberFinset (2 ^ s' * q)).card) ∧
  (∀ q : ℕ, q.Prime → q % 2 = 1 →
    ((∀ s : ℕ, 1 ≤ s →
      (totientFiberFinset (2 ^ s * q)).card = 0 ∨
      (totientFiberFinset (2 ^ s * q)).card = 2) ↔
     (∀ s : ℕ, 1 ≤ s → totientFiberFinset (2 ^ s * q) = ∅))) ∧
  (∀ q : ℕ, q.Prime →
    q ≡ sierpinskiMirrorResidue [MOD sierpinskiMirrorModulus] →
    q % 2 = 1 ∧ ∀ s : ℕ, 1 ≤ s → totientFiberFinset (2 ^ s * q) = ∅) ∧
  Set.Infinite {q : ℕ | q.Prime ∧ q % 2 = 1 ∧
    ∀ s : ℕ, 1 ≤ s →
      (totientFiberFinset (2 ^ s * q)).card = 0 ∨
      (totientFiberFinset (2 ^ s * q)).card = 2}

/-- **Pre-Horizon Linear Growth, Post-Horizon Permanent Floor, and Strict Euler-Horizon
Non-Monotonicity of `s ↦ |X_{2^s q}|` at He's Table-2 Prime `q = 31`**. -/
def CarmichaelMirrorEulerHorizonNonMonotonicity : Prop :=
  (∀ q a d : ℕ, q.Prime → q % 2 = 1 → 1 ≤ a → (2 ^ a * q + 1).Prime → d < 32 →
    d + 2 ≤ (totientFiberFinset (2 ^ (a + d) * q)).card) ∧
  (∀ q a s : ℕ, q.Prime → q % 2 = 1 → 1 ≤ a → (2 ^ a * q + 1).Prime → a + 32 ≤ s →
    32 ≤ (totientFiberFinset (2 ^ s * q)).card) ∧
  (∀ s : ℕ, 1 ≤ s → s ≤ 7 → (totientFiberFinset (2 ^ s * 31)).card = 0) ∧
  (∀ s : ℕ, 8 ≤ s → s ≤ 39 → (totientFiberFinset (2 ^ s * 31)).card = s - 6) ∧
  (totientFiberFinset (2 ^ 39 * 31)).card = 33 ∧
  (totientFiberFinset (2 ^ 40 * 31)).card = 32 ∧
  (∃ q s : ℕ, q.Prime ∧ q % 2 = 1 ∧ 1 ≤ s ∧
    (totientFiberFinset (2 ^ (s + 1) * q)).card <
      (totientFiberFinset (2 ^ s * q)).card)

/-! ## Claims -/

def Claim.carmichaelMirrorFamilyMasterFormula : Prop :=
  CarmichaelMirrorFamilyMasterFormula

def Claim.carmichaelMirrorDichotomyCollapseResolution : Prop :=
  CarmichaelMirrorDichotomyCollapseResolution

def Claim.carmichaelMirrorEulerHorizonNonMonotonicity : Prop :=
  CarmichaelMirrorEulerHorizonNonMonotonicity

end TruthMines.NumberTheory.CarmichaelTotientMirrorFamily

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Statements for the Parity of `k`-th Roots of Permutations

Declares `signedRootCount`, `pValFloor`, and the seven settled headline claims resolving
Conjecture 1.4 of L. M. Rivera (`arXiv:2611.38356v1`) together with the exact `p`-adic valuation
theorem and universal sufficiency classification (`c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.PermRootParity

open scoped BigOperators

/-- Signed number of solutions of `π ^ k = 1` in the symmetric group on `Fin c`. -/
def signedRootCount (k c : ℕ) : ℤ :=
  ∑ π : Equiv.Perm (Fin c), if π ^ k = 1 then (Equiv.Perm.sign π : ℤ) else 0

/-- Target `p`-adic valuation `-(n * (v + 1) + ν_p(n!))` for the `n`-th coefficient of the
Artin–Hasse tail factor `H_{p,k}(X)`. -/
def pValFloor (p v n : ℕ) : ℤ :=
  -((n * (v + 1) + padicValNat p (Nat.factorial n)) : ℤ)

/-! ## Claims -/

/-- For every positive integer `k` and every `c ≥ 2`, `signedRootCount k c = 0` forces
`c * (c - 1) ∣ k`. -/
def Claim.signedRootCount_eq_zero_dvd : Prop :=
  ∀ {k c : ℕ}, 0 < k → 2 ≤ c → signedRootCount k c = 0 → c * (c - 1) ∣ k

/-- Conjecture 1.4 of L. M. Rivera (`arXiv:2611.38356v1`, Section 1): for every positive even
integer `k` and every `c ≥ 2`, `signedRootCount k c = 0` forces `c * (c - 1) ∣ k`. -/
def Claim.riveraSignedRootDivisibility : Prop :=
  ∀ k c : ℕ, 0 < k → Even k → 2 ≤ c → signedRootCount k c = 0 → c * (c - 1) ∣ k

/-- Exact `p`-adic valuation of `signedRootCount` at prime-power multiples dividing `c` or `c - 1`. -/
def Claim.signedRootExactPadicValuation : Prop :=
  ∀ (k c p : ℕ) [Fact p.Prime], 0 < k →
    (1 ≤ c → p ^ (padicValNat p k + 1) ∣ c →
      signedRootCount k c ≠ 0 ∧
        (padicValInt p (signedRootCount k c) : ℤ) =
          (padicValNat p (Nat.factorial c) : ℤ) +
            pValFloor p (padicValNat p k) (c / p ^ (padicValNat p k + 1))) ∧
    (2 ≤ c → p ^ (padicValNat p k + 1) ∣ c - 1 →
      signedRootCount k c ≠ 0 ∧
        (padicValInt p (signedRootCount k c) : ℤ) =
          (padicValNat p (Nat.factorial c) : ℤ) +
            pValFloor p (padicValNat p k) (c / p ^ (padicValNat p k + 1)))

/-- Exact zero classification for `{2, 3}`-smooth exponents `k = 2 ^ a * 3 ^ b` (`a ≥ 1`, `c ≥ 2`). -/
def Claim.smooth2And3SignedRootZeros : Prop :=
  ∀ a b c : ℕ, 1 ≤ a → 2 ≤ c →
    (signedRootCount (2 ^ a * 3 ^ b) c = 0 ↔
      c = 2 ∨ (c = 3 ∧ 1 ≤ b) ∨ (c = 4 ∧ 2 ≤ a ∧ 1 ≤ b) ∨ (c = 9 ∧ 3 ≤ a ∧ 2 ≤ b))

/-- Exact divisibility equivalence `signedRootCount k c = 0 ↔ c * (c - 1) ∣ k` for
`c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`. -/
def Claim.smallSufficiencySignedRootZeros : Prop :=
  ∀ k c : ℕ, 0 < k → c ∈ ({2, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ) →
    (signedRootCount k c = 0 ↔ c * (c - 1) ∣ k)

/-- Exact set `{2, 3, 4, 5, 6, 7, 9, 10}` of universally sufficient degrees `c ≥ 2`. -/
def Claim.signedRootSufficiencyExactSet : Prop :=
  ∀ c : ℕ, 2 ≤ c →
    ((∀ k : ℕ, 0 < k → c * (c - 1) ∣ k → signedRootCount k c = 0) ↔
      c ∈ ({2, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ))

/-- Canonical product zero classification (`k = c * (c - 1)`):
`signedRootCount (c * (c - 1)) c = 0 ↔ c ∈ {2, 3, 4, 5, 6, 7, 9, 10}` for all `c ≥ 2`. -/
def Claim.canonicalProductSignedRootZeros : Prop :=
  ∀ c : ℕ, 2 ≤ c →
    (signedRootCount (c * (c - 1)) c = 0 ↔
      c ∈ ({2, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ))

end TruthMines.Results.PermRootParity

module

public import Mathlib.Data.Nat.ModEq
public import TruthMines.Results.ZarembaHyperbinaryRadical.Statement

set_option autoImplicit false

/-!
# Auxiliary Definitions for Hyperbinary and Seed-Reduced Radical Bounds on Zaremba's Conjecture

Supporting computable definitions and decidability instances that accompany the core definitions in
`TruthMines.Results.ZarembaHyperbinaryRadical.Statement`.
-/

@[expose] public section

namespace TruthMines.Results.ZarembaHyperbinaryRadical

/-- Rational value `[0; c₁, c₂, …, cᵣ]` of a finite simple continued-fraction word in `(0, 1)`. -/
def evalCF : List ℕ → ℚ
  | [] => 0
  | c :: rest => 1 / ((c : ℚ) + evalCF rest)

/-- Canonical non-degenerate simple continued-fraction word in `(0, 1)`: nonempty, all entries
positive, and final partial quotient at least `2`. -/
def IsCanonicalCF (w : List ℕ) : Prop :=
  w ≠ [] ∧ (∀ c ∈ w, 1 ≤ c) ∧ 2 ≤ w.getLastD 0

instance instDecidableIsCanonicalCF (w : List ℕ) : Decidable (IsCanonicalCF w) := by
  unfold IsCanonicalCF
  infer_instance

instance instDecidableIsFoldableCF (M : ℕ) (w : List ℕ) : Decidable (IsFoldableCF M w) := by
  unfold IsFoldableCF
  infer_instance

/-- Base-`2` evaluation `∑ᵢ eᵢ 2ⁱ` of a list of redundant binary digits `[e₀, e₁, …]`. -/
def evalHyperbinary : List ℕ → ℕ
  | [] => 0
  | e :: es => e + 2 * evalHyperbinary es

end TruthMines.Results.ZarembaHyperbinaryRadical

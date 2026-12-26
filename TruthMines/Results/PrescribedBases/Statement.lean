module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic

/-! # Restricted additive bases and the direction problem -/

@[expose] public section

open scoped Pointwise

namespace TruthMines.Results.PrescribedBases

/-- Every residue is a sum of exactly h pairwise distinct elements of A. -/
def Restricted {n : ℕ} (h : ℕ) (A : Finset (ZMod n)) : Prop :=
  ∀ x : ZMod n, ∃ y : Fin h ↪ ZMod n, (∀ i, y i ∈ A) ∧ ∑ i, y i = x

/-- Every nonzero vector is parallel to a difference of two distinct points. -/
def AllDirections {p : ℕ} (S : Finset (ZMod p × ZMod p)) : Prop :=
  ∀ a b : ZMod p, (a, b) ≠ (0, 0) →
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ a * (x.2 - y.2) = b * (x.1 - y.1)

/-- At every fixed order the counting bound is asymptotically attainable
for every sufficiently large modulus, even with distinct summands. -/
def Claim.sharp_prescribed : Prop :=
  ∀ (h : ℕ), 2 ≤ h → ∀ (ε : ℝ), 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, ∃ A : Finset (ZMod n), Restricted h A ∧
      (A.card : ℝ) ^ h ≤ ((h.factorial : ℝ) + ε) * n

/-- Counting the h-element subsets gives the binomial lower bound. -/
def Claim.restricted_count : Prop :=
  ∀ {h n : ℕ} [NeZero n] {A : Finset (ZMod n)}, Restricted h A → n ≤ A.card.choose h

/-- Counting the h-element subsets gives `h! * n ≤ A.card ^ h`. -/
def Claim.restricted_lower : Prop :=
  ∀ {h n : ℕ} [NeZero n] {A : Finset (ZMod n)}, Restricted h A → h.factorial * n ≤ A.card ^ h

/-- Asymptotically sharp sets determining all directions in the prime plane. -/
def Claim.sharp_directions : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ N : ℕ, ∀ p ≥ N, Nat.Prime p →
      ∃ S : Finset (ZMod p × ZMod p), AllDirections S ∧
        (S.card : ℝ) ^ 2 ≤ (2 + ε) * p

/-- The counting ratio in Green 33 holds for every sufficiently large modulus,
in particular for every sufficiently large prime. -/
def Claim.green_33_strong : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∃ A : Finset (ZMod n), A + A = Finset.univ ∧
      |(A.card : ℝ) / Real.sqrt n - Real.sqrt 2| < ε

end TruthMines.Results.PrescribedBases

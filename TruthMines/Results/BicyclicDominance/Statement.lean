module

public import TruthMines.Results.BicyclicCoinvariants.Statement
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Sharp lower bounds for all minimal square bicyclic presentations
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicDominance

open Finset TruthMines.Results.BicyclicCoinvariants
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

/-- A square matrix over the two cyclic directions, written as a polynomial
in x with coefficients in ℤ_p⟦y⟧. The augmentation is zero modulo p.
Neither linear coefficient is assumed invertible. -/
def operator {d : ℕ} (A H C : Mat p s) (E : Fin d → Mat p s) (a b n : ℕ) :
    AddMonoid.End (Columns p s a b n) :=
  let x := rotate p s a b n - 1
  blocks a b n A * x - (blocks a b n (Y p s*H + (p : Mat p s)*C) +
    ∑ i, blocks a b n (E i) * x^(i.val+2))

/-- The size of the presented module modulo p^n. -/
def size {d : ℕ} (A H C : Mat p s) (E : Fin d → Mat p s) (a b n : ℕ) : ℕ :=
  Nat.card (Columns p s a b n ⧸ (operator A H C E a b n).range)

/-- The proposed minimum with fixed augmentation, evaluated at precision n.
At a = b = 0 only the matrix pC at y = 0 remains. -/
def bound (C : Mat p s) (a b n : ℕ) : ℕ :=
  p ^ (s * (min n (a+b) + ∑ j ∈ range b, (p^(j+1) - p^j) * min n (a+b - (2*j+1)))) *
    size 0 0 C (0 : Fin 0 → Mat p s) 0 0 (n-(a+b))

abbrev Fiber (p s : ℕ) := Fin s → ZMod p

/-- The residual pencil A·x - H·y evaluated at (1,0) or (t,1). -/
def pencil (A H : Mat p s) : Option (ZMod p) → Matrix (Fin s) (Fin s) (ZMod p)
  | none => (PadicInt.toZMod.comp PowerSeries.constantCoeff).mapMatrix A
  | some t => t • (PadicInt.toZMod.comp PowerSeries.constantCoeff).mapMatrix A -
      (PadicInt.toZMod.comp PowerSeries.constantCoeff).mapMatrix H

/-- Product over all p+1 directions, so the log to base p is the
sum of the nullities of the pencil. -/
def defect (A H : Mat p s) : ℕ :=
  ∏ l, Nat.card { v : Fiber p s // pencil A H l *ᵥ v = 0 }

/-- Every truncation has the given lower bound, with no tangent condition.
For each size at least two and each fixed C there is a single presentation
attaining the lower bound at all rectangles and precisions simultaneously.
The order at the first square modulo p² bounds the total defect,
and equality to the universal minimum there detects equality everywhere. -/
def Claim.dominance : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (s : ℕ) (C : Mat p s),
    (∀ (A H : Mat p s) (d : ℕ) (E : Fin d → Mat p s) (a b n : ℕ), b ≤ a →
      0 < bound C a b n ∧ bound C a b n ≤ size A H C E a b n) ∧
    (2 ≤ s → ∃ H : Mat p s, ∀ a b n : ℕ, b ≤ a →
      size 1 H C (0 : Fin 0 → Mat p s) a b n = bound C a b n) ∧
    (∀ (A H : Mat p s) (d : ℕ) (E : Fin d → Mat p s),
      p^(s*(p+1)) * defect A H ≤ size A H C E 1 1 2 ∧
      (size A H C E 1 1 2 = p^(s*(p+1)) ↔
        ∀ a b n : ℕ, b ≤ a → size A H C E a b n = bound C a b n))

end TruthMines.Results.BicyclicDominance

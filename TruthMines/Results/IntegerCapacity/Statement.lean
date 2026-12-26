module

public import TruthMines.Results.FractionLattices.Statement
public import TruthMines.Core.Combinatorics.StrongProductCapacity

/-!
# Statements for Strict Growth of Fraction-Graph Capacity Above Every Integer

Defines the recursive side-count `dimension` and states the finite `k`-ary code construction
`Claim.code`, strict growth above every integer `Claim.strict_growth`, and the classification
`Claim.strict_iff` of when Shannon capacity strictly exceeds the independence number.
-/

@[expose] public noncomputable section

open Finset SimpleGraph
open TruthMines.Results.FractionLattices TruthMines.Core.Combinatorics
open scoped Classical

namespace TruthMines.Results.IntegerCapacity

/-- Number of coordinates after recursively replacing each short side a
by sides a+k−1 and ka, stopping when every side is at least m. -/
def dimension (k m a : ℕ) : ℕ :=
  if 2 ≤ k ∧ 0 < a ∧ a < m then
    dimension k m (a + (k-1)) + dimension k m (k*a)
  else 1
termination_by m - a
decreasing_by
  · omega
  · have h : 2*a ≤ k*a := Nat.mul_le_mul_right _ (by omega)
    omega

/-! ## Claims -/

/-- A k-ary extension of the construction for complements of odd cycles. -/
def Claim.code : Prop :=
  ∀ {k m p q : ℕ}, 2 ≤ k → 0 < q → (k*m+1)*q ≤ p*m →
    ∃ S : Finset (Fin (dimension k m 1) → Fin p),
      S.card = k ^ dimension k m 1 + 1 ∧
      (strongPower (fractionGraph p q) (dimension k m 1)).IsIndepSet (S : Set _)

/-- Fraction-graph capacity is strictly above every integer strictly
below the parameter, including every odd k at least three. -/
def Claim.strict_growth : Prop :=
  ∀ {k p q : ℕ}, 2 ≤ k → 0 < q → k*q < p →
    (k : ℝ) < shannonCapacity (fractionGraph p q)

/-- A fraction graph of parameter at least two benefits from coding
across uses exactly when the parameter is nonintegral. -/
def Claim.strict_iff : Prop :=
  ∀ {p q : ℕ}, 0 < q → 2*q ≤ p →
    (((fractionGraph p q).indepNum : ℝ) < shannonCapacity (fractionGraph p q) ↔ ¬ q ∣ p)

end TruthMines.Results.IntegerCapacity

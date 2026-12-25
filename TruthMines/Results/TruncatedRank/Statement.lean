module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Statements for Exact G-Stable Rank of Truncated Polynomial Multiplication

Defines the weighted G-stable rank `stableRank` of the truncated polynomial multiplication
tensor in the basis formulation of Derksen (Section 4), the threshold characterization
`Threshold`, and the unit-cost formula `value` from Chang–Gesmundo–Zuiddam (Theorem 3.5).
-/

@[expose] public noncomputable section

open Finset Module

namespace TruthMines.Results.TruncatedRank

abbrev Ix (D : ℕ) := Fin (D + 1)

def plane (I : Type) [Fintype I] [DecidableEq I] (D : ℕ) : Finset (I → Ix D) :=
  univ.filter fun a => ∑ i, (a i).val = D

/-- Coefficient of `x^D` in a product of truncated polynomials. The last
leg tests the output in the basis dual under the coefficient pairing. -/
def topCoeff {K I : Type} [Field K] [Fintype I] [DecidableEq I] {D : ℕ}
    (P : I → Ix D → K) : K :=
  ∑ a ∈ plane I D, ∏ i, P i (a i)

abbrev LegBases (I K : Type) [Field K] (D : ℕ) :=
  I → Basis (Ix D) K (Ix D → K)

/-- Nonnegative fractional cover of all nonzero coordinates in some bases. -/
def Cover {K I : Type} [Field K] [Fintype I] [DecidableEq I] {D : ℕ}
    (b : LegBases I K D) (w : I → Ix D → ℝ) : Prop :=
  (∀ i j, 0 ≤ w i j) ∧ ∀ z : I → Ix D, topCoeff (fun i => b i (z i)) ≠ 0 →
    1 ≤ ∑ i, w i (z i)

def costs (K : Type) [Field K] {I : Type} [Fintype I] [DecidableEq I]
    (D : ℕ) (α : I → ℝ) : Set ℝ :=
  {c | ∃ (b : LegBases I K D) (w : I → Ix D → ℝ), Cover b w ∧
    c = ∑ i, α i * ∑ j, w i j}

/-- G-stable rank of the truncated multiplication tensor, using all ground-field bases. -/
def stableRank (K : Type) [Field K] {I : Type} [Fintype I] [DecidableEq I]
    (D : ℕ) (α : I → ℝ) : ℝ :=
  sInf (costs K D α)

def Threshold {I : Type} [Fintype I] (D : ℕ) (α : I → ℝ) (t : ℝ) : Prop :=
  (∀ i, t ≤ α i * (D + 1 : ℝ)) ∧
  ∀ l : I → ℕ, (∀ i, l i ≤ D + 1) →
    2 * t * ((∑ i, (l i : ℝ)) - D) ≤ ∑ i, α i * l i * (l i + 1 : ℝ)

/-- The upper bound from Chang, Gesmundo and Zuiddam, Theorem 3.5,
where `m` is the order, `q` the quotient and `r` the remainder of `2D` by `m`. -/
def value (m q r : ℕ) : ℝ :=
  (m : ℝ) * (q + 1 : ℝ) * (q + 2 : ℝ) / (m * (q + 2 : ℝ) - r)

/-! ## Claims -/

/-- All weights are allowed to be unequal. The singleton inequalities
and the family of integer threshold inequalities characterize the rank. -/
def Claim.weighted_rank_iff : Prop :=
  ∀ (K : Type) [Field K] {I : Type} [Fintype I] [DecidableEq I] {D : ℕ} {α : I → ℝ} {t : ℝ},
    2 ≤ Fintype.card I → (∀ i, 0 ≤ α i) → 0 ≤ t →
    (t ≤ stableRank K D α ↔ Threshold D α t)

/-- Equality in Chang–Gesmundo–Zuiddam, Theorem 3.5. Here `d = D + 1`,
the number of tensor legs is `k + 1`, and all basis choices are allowed. -/
def Claim.truncated_exact : Prop :=
  ∀ (K : Type) [Field K] (k D : ℕ), 0 < k →
    stableRank K D (fun _ : Fin (k + 1) => 1) =
      value (k + 1) (2 * D / (k + 1)) (2 * D % (k + 1))

end TruthMines.Results.TruncatedRank

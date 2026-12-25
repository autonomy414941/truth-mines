module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statement: Sharp order of almost affine invariance over prime fields

States `Claim.sharp_affine_invariance`: uniformly for prime `p` and `K ≥ 2`,
the optimal worst-case number of changed points under affine maps `x ↦ a * x + b`
with `0 < |a| ≤ K`, `|b| ≤ K` is of order `p * min 1 (K / log p)`.
-/

@[expose] public section

namespace TruthMines.Results.AffineInvariance

open Finset
open scoped Classical

variable {p : ℕ}

/-- A residue with an integer representative in `[-K, K]`. -/
def small (K : ℕ) (x : ZMod p) : Prop :=
  ∃ n : ℕ, n ≤ K ∧ (x = n ∨ x = -(n : ZMod p))

/-- The nonconstant affine maps with both coefficients small. -/
def allowed (K : ℕ) (a b : ZMod p) : Prop :=
  a ≠ 0 ∧ small K a ∧ small K b

/-- Count the points on which membership changes under `x ↦ a * x + b`.
For a permutation this equals the size of the symmetric difference with the image. -/
noncomputable def changes [NeZero p] (A : Finset (ZMod p)) (a b : ZMod p) : ℝ :=
  ((univ.filter fun x => ¬(x ∈ A ↔ a * x + b ∈ A)).card : ℝ)

/-- The predicted order for the number of changed points. -/
noncomputable def scale (p K : ℕ) : ℝ :=
  (p : ℝ) * min 1 ((K : ℝ) / Real.log p)

/-- Uniformly for prime `p` and `K ≥ 2`, the optimal worst-case number of changed
points is of order `p * min 1 (K / log p)`. The lower bound holds on the full
middle half of the density range. The construction has size exactly `⌊p / 2⌋`. -/
def Claim.sharp_affine_invariance : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (K : ℕ), 2 ≤ K →
    (∀ A : Finset (ZMod p), p ≤ 4 * A.card → 4 * A.card ≤ 3 * p →
      ∃ a b : ZMod p, allowed K a b ∧ scale p K ≤ C * changes A a b) ∧
    (∃ A : Finset (ZMod p), A.card = p / 2 ∧
      ∀ a b : ZMod p, allowed K a b → changes A a b ≤ C * scale p K)

end TruthMines.Results.AffineInvariance

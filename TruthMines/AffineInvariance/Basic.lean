module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The uniform error in almost affine invariance -/

@[expose] public section

namespace TruthMines.AffineInvariance

open Finset
open scoped Classical

variable {p : ℕ}

/-- A residue with an integer representative in `[-K,K]`. -/
def small (K : ℕ) (x : ZMod p) : Prop :=
  ∃ n : ℕ, n ≤ K ∧ (x = n ∨ x = -(n : ZMod p))

/-- The nonconstant affine maps with both coefficients small. -/
def allowed (K : ℕ) (a b : ZMod p) : Prop :=
  a ≠ 0 ∧ small K a ∧ small K b

/-- Count the points on which membership changes under `x ↦ a*x+b`.
For a permutation this equals the size of the symmetric difference with the image. -/
noncomputable def changes [NeZero p] (A : Finset (ZMod p)) (a b : ZMod p) : ℝ :=
  ((univ.filter fun x => ¬(x ∈ A ↔ a * x + b ∈ A)).card : ℝ)

/-- The predicted order for the number of changed points. -/
noncomputable def scale (p K : ℕ) : ℝ :=
  (p : ℝ) * min 1 ((K : ℝ) / Real.log p)

end TruthMines.AffineInvariance
